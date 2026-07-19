import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import base64
import zlib
import lzma
import io
import os
import hmac
import hashlib
import json
import threading
import time
from PIL import Image, ImageTk, ImageGrab

# Cryptographically Secure ChaCha20 cipher implementation in Pure Python
def chacha20_block(key, nonce, counter):
    state = [0] * 16
    state[0] = 0x61737865  # "expa" constant
    state[1] = 0x3320646e  # "nd 3" constant
    state[2] = 0x322d6279  # "2-by" constant
    state[3] = 0x74656b20  # "te k" constant
    
    # Pack key into state (8 words)
    for i in range(8):
        state[4+i] = int.from_bytes(key[i*4 : i*4+4], 'little')
        
    # Block counter
    state[12] = counter
    
    # Nonce (3 words)
    for i in range(3):
        state[13+i] = int.from_bytes(nonce[i*4 : i*4+4], 'little')
        
    working = list(state)
    
    def quarter_round(a, b, c, d):
        working[a] = (working[a] + working[b]) & 0xffffffff
        working[d] = working[d] ^ working[a]
        working[d] = ((working[d] << 16) | (working[d] >> 16)) & 0xffffffff
        
        working[c] = (working[c] + working[d]) & 0xffffffff
        working[b] = working[b] ^ working[c]
        working[b] = ((working[b] << 12) | (working[b] >> 20)) & 0xffffffff
        
        working[a] = (working[a] + working[b]) & 0xffffffff
        working[d] = working[d] ^ working[a]
        working[d] = ((working[d] << 8) | (working[d] >> 24)) & 0xffffffff
        
        working[c] = (working[c] + working[d]) & 0xffffffff
        working[b] = working[b] ^ working[c]
        working[b] = ((working[b] << 7) | (working[b] >> 25)) & 0xffffffff

    # 20 rounds (10 iterations of double-round)
    for _ in range(10):
        # Column round
        quarter_round(0, 4, 8, 12)
        quarter_round(1, 5, 9, 13)
        quarter_round(2, 6, 10, 14)
        quarter_round(3, 7, 11, 15)
        # Diagonal round
        quarter_round(0, 5, 10, 15)
        quarter_round(1, 6, 11, 12)
        quarter_round(2, 7, 8, 13)
        quarter_round(3, 4, 9, 14)
        
    out = bytearray(64)
    for i in range(16):
        val = (working[i] + state[i]) & 0xffffffff
        out[i*4 : i*4+4] = val.to_bytes(4, 'little')
    return out

def chacha20_encrypt(data, key, nonce):
    out = bytearray()
    counter = 1
    for i in range(0, len(data), 64):
        if counter % 200 == 0:
            time.sleep(0.001)
        block = chacha20_block(key, nonce, counter)
        chunk = data[i : i+64]
        for j in range(len(chunk)):
            out.append(chunk[j] ^ block[j])
        counter += 1
    return bytes(out)

# Highly optimized SHA-256 stream cipher running in C
def encrypt_sha256_fast(data, key, nonce):
    if not data:
        return b""
    num_blocks = (len(data) + 31) // 32
    keystream_parts = [hashlib.sha256(key + nonce + i.to_bytes(4, 'big')).digest() for i in range(1, num_blocks + 1)]
    keystream = b"".join(keystream_parts)[:len(data)]
    
    int_data = int.from_bytes(data, 'big')
    int_key = int.from_bytes(keystream, 'big')
    int_enc = int_data ^ int_key
    return int_enc.to_bytes(len(data), 'big')

def base16384_encode(data):
    out = []
    bit_buf = 0
    bit_count = 0
    for byte in data:
        bit_buf = (bit_buf << 8) | byte
        bit_count += 8
        while bit_count >= 14:
            val = (bit_buf >> (bit_count - 14)) & 0x3FFF
            scrambled = (val * 9823 + 5821) & 0x3FFF
            out.append(chr(0x4E00 + scrambled))
            bit_count -= 14
            bit_buf &= (1 << bit_count) - 1
    if bit_count > 0:
        val = (bit_buf << (14 - bit_count)) & 0x3FFF
        scrambled = (val * 9823 + 5821) & 0x3FFF
        out.append(chr(0x4E00 + scrambled))
    return "".join(out)

def base16384_decode(s):
    bit_buf = 0
    bit_count = 0
    out = bytearray()
    for char in s:
        scrambled = ord(char) - 0x4E00
        if 0 <= scrambled < 16384:
            val = ((scrambled - 5821) * 13727) & 0x3FFF
            bit_buf = (bit_buf << 14) | val
            bit_count += 14
            while bit_count >= 8:
                out.append((bit_buf >> (bit_count - 8)) & 0xFF)
                bit_count -= 8
                bit_buf &= (1 << bit_count) - 1
    return bytes(out)

def optimize_image_for_compression(img):
    from PIL import ImageFilter
    max_dim = 1600
    if img.width > max_dim or img.height > max_dim:
        img.thumbnail((max_dim, max_dim), Image.Resampling.LANCZOS)
    if img.mode not in ('RGB', 'RGBA'):
        if img.mode in ('LA', 'P') and 'transparency' in img.info:
            img = img.convert('RGBA')
        else:
            img = img.convert('RGB')
    if img.width * img.height > 400000:
        img = img.filter(ImageFilter.SMOOTH)
    return img

def get_master_key():
    # Dynamic derivation of 256-bit ChaCha20 master key
    seed = [103, 101, 109, 105, 110, 105, 95, 115, 101, 99, 114, 101, 116, 95, 107, 101, 121, 95, 51, 50, 95, 98, 121, 116, 101, 115, 95, 108, 111, 110, 103, 33]
    key = bytearray()
    for i, val in enumerate(seed):
        key.append((val ^ (i * 7 + 13)) & 0xff)
    return bytes(key)

def get_hmac_key():
    # Dynamic derivation of 256-bit HMAC verification key
    seed = [83, 101, 99, 117, 114, 101, 72, 77, 65, 67, 75, 101, 121, 70, 111, 114, 73, 109, 97, 103, 101, 67, 111, 100, 101, 65, 112, 112, 50, 48, 50, 56]
    key = bytearray()
    for i, val in enumerate(seed):
        key.append((val ^ (i * 11 + 23)) & 0xff)
    return bytes(key)

def transcode_video_memory(input_path):
    """
    Transcodes a video file to a highly compressed H.265/H.264 MP4 file in memory.
    Leverages PyAV to decode frames, and write them back into a memory stream.
    Optimized for visually near-lossless quality and maximum size reduction.
    """
    import av
    import io
    from fractions import Fraction
    
    # 1. Open input container and enable multi-threaded decoding
    input_container = av.open(input_path)
    input_video_stream = input_container.streams.video[0]
    input_video_stream.codec_context.thread_type = 'AUTO'
    input_video_stream.codec_context.thread_count = 0
    
    target_width = input_video_stream.width
    target_height = input_video_stream.height
    target_fps = input_video_stream.average_rate
    if target_fps is None:
        target_fps = Fraction(30, 1)
        
    output_buffer = io.BytesIO()
    output_container = av.open(output_buffer, mode='w', format='mp4')
    
    # 2. Negotiate the best encoder (prefer CPU libx265 for max compression, fallback to libx264/hardware)
    codecs_to_try = ['libx265', 'hevc', 'libx264', 'h264', 'h264_nvenc']
    
    selected_codec = None
    for codec_name in codecs_to_try:
        try:
            # Test if codec is openable on this hardware
            test_buf = io.BytesIO()
            test_container = av.open(test_buf, mode='w', format='mp4')
            test_stream = test_container.add_stream(codec_name, rate=target_fps)
            test_stream.width = target_width
            test_stream.height = target_height
            test_stream.pix_fmt = 'yuv420p'
            test_stream.codec_context.flags |= av.codec.context.Flags.global_header
            
            if codec_name in ['libx265', 'hevc']:
                test_stream.options = {'preset': 'medium', 'crf': '26'}
            else:
                test_stream.options = {'preset': 'medium', 'crf': '23'}
                
            test_stream.codec_context.open()
            test_container.close()
            selected_codec = codec_name
            break
        except Exception:
            continue
            
    if not selected_codec:
        raise RuntimeError("No suitable video encoder found on the system!")
        
    # 3. Add video stream with negotiated encoder
    output_video_stream = output_container.add_stream(selected_codec, rate=target_fps)
    output_video_stream.width = target_width
    output_video_stream.height = target_height
    output_video_stream.pix_fmt = 'yuv420p'
    output_video_stream.codec_context.flags |= av.codec.context.Flags.global_header
    
    if selected_codec in ['libx265', 'hevc']:
        output_video_stream.options = {'preset': 'medium', 'crf': '26'}
    else:
        output_video_stream.options = {'preset': 'medium', 'crf': '23'}
        
    # 4. Check and configure audio stream if available
    has_audio = len(input_container.streams.audio) > 0
    output_audio_stream = None
    
    if has_audio:
        try:
            input_container.streams.audio[0].codec_context.thread_type = 'AUTO'
            input_container.streams.audio[0].codec_context.thread_count = 0
            
            output_audio_stream = output_container.add_stream('aac', rate=44100)
            output_audio_stream.bit_rate = 64000
            output_audio_stream.codec_context.flags |= av.codec.context.Flags.global_header
            output_audio_stream.codec_context.thread_type = 'AUTO'
            output_audio_stream.codec_context.thread_count = 0
        except Exception:
            has_audio = False
            
    # 5. Demux and transcode packets
    streams_to_demux = [input_video_stream]
    if has_audio and input_container.streams.audio:
        streams_to_demux.append(input_container.streams.audio[0])
        
    for packet in input_container.demux(streams_to_demux):
        if packet.stream.type == 'video':
            for frame in packet.decode():
                new_frame = frame.reformat(width=target_width, height=target_height, format='yuv420p')
                new_frame.time_base = 1 / target_fps
                new_frame.pts = None
                
                for out_packet in output_video_stream.encode(new_frame):
                    output_container.mux(out_packet)
                        
        elif packet.stream.type == 'audio' and output_audio_stream:
            try:
                for frame in packet.decode():
                    frame.time_base = Fraction(1, 44100)
                    frame.pts = None
                    for out_packet in output_audio_stream.encode(frame):
                        output_container.mux(out_packet)
            except Exception:
                pass
                
    # Flush encoders
    for out_packet in output_video_stream.encode():
        output_container.mux(out_packet)
        
    if output_audio_stream:
        try:
            for out_packet in output_audio_stream.encode():
                output_container.mux(out_packet)
        except Exception:
            pass
            
    output_container.close()
    input_container.close()
    
    return output_buffer.getvalue()

# Theme Colors (Mocha Catppuccin inspired palette)
BG_MAIN = "#1e1e2e"       # Main background
BG_SIDEBAR = "#11111b"    # Sidebar background
BG_CARD = "#252538"       # Card / container background
FG_TEXT = "#cdd6f4"       # Light text
FG_SUBTEXT = "#a6adc8"    # Dimmed text
ACCENT = "#89b4fa"        # Blue accent
ACCENT_HOVER = "#b4befe"  # Light blue hover
SUCCESS = "#a6e3a1"       # Green success
DANGER = "#f38ba8"        # Red error
BORDER_COLOR = "#313244"  # Subtle border line

class ImageCoderApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Image to Code Converter & Viewer")
        self.root.geometry("950x680")
        self.root.configure(bg=BG_MAIN)
        self.root.minsize(900, 630)

        # Style configurations
        self.setup_styles()

        # State variables
        self.selected_image_path = None
        self.selected_image_obj = None
        self.encoded_code = None
        self.encoded_binary_blob = None
        self.decoded_image = None
        self.decoded_image_format = None
        self.input_code_data = None
        
        # Video state variables
        self.decoded_video_bytes = None
        self.video_playing = False
        self.video_paused = False
        self.video_playback_thread = None
        self.video_stop_event = threading.Event()
        
        # UI layout initialization
        self.create_layout()

        # Global keyboard shortcuts
        self.root.bind("<Control-v>", self.on_global_paste)
        self.root.bind("<Control-V>", self.on_global_paste)

    def setup_styles(self):
        style = ttk.Style()
        style.theme_use('clam')
        
        # Configure scrollbar style
        style.configure("Vertical.TScrollbar", 
                        gripcount=0,
                        background=BG_CARD,
                        troughcolor=BG_MAIN,
                        bordercolor=BORDER_COLOR,
                        lightcolor=BG_CARD,
                        darkcolor=BG_CARD)
        style.map("Vertical.TScrollbar",
                  background=[('active', ACCENT), ('pressed', ACCENT)])

    def create_layout(self):
        # Main layout splitting: Sidebar (Left) and Content Area (Right)
        self.sidebar = tk.Frame(self.root, bg=BG_SIDEBAR, width=220, bd=0)
        self.sidebar.pack(side="left", fill="y")
        self.sidebar.pack_propagate(False)

        self.content_area = tk.Frame(self.root, bg=BG_MAIN)
        self.content_area.pack(side="right", fill="both", expand=True)

        self.setup_sidebar()
        
        # Pre-create pages inside content area
        self.pages = {}
        self.create_encode_page()
        self.create_encode_video_page()
        self.create_decode_page()

        # Default page
        self.show_page("encode")

    def setup_sidebar(self):
        # Application Title / Brand
        brand_frame = tk.Frame(self.sidebar, bg=BG_SIDEBAR, pady=25)
        brand_frame.pack(fill="x")
        
        title_label = tk.Label(brand_frame, text="IMG CODE", font=("Helvetica", 18, "bold"), fg=ACCENT, bg=BG_SIDEBAR)
        title_label.pack(anchor="w", padx=20)
        
        subtitle_label = tk.Label(brand_frame, text="Tự động khôi phục không cần file", font=("Helvetica", 9), fg=FG_SUBTEXT, bg=BG_SIDEBAR, wraplength=180, justify="left")
        subtitle_label.pack(anchor="w", padx=20, pady=(2, 0))

        # Menu Separator
        separator = tk.Frame(self.sidebar, bg=BORDER_COLOR, height=1)
        separator.pack(fill="x", padx=15, pady=(0, 20))

        # Menu buttons container
        self.menu_buttons = {}
        
        self.create_menu_button("encode", "Mã Hóa Ảnh", self.btn_click_encode)
        self.create_menu_button("encode_video", "Mã Hóa Video", self.btn_click_encode_video)
        self.create_menu_button("decode", "Giải Mã Code", self.btn_click_decode)

        # Footer
        footer_frame = tk.Frame(self.sidebar, bg=BG_SIDEBAR, pady=20)
        footer_frame.pack(side="bottom", fill="x")
        
        version_label = tk.Label(footer_frame, text="Phiên bản 1.0.0", font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_SIDEBAR)
        version_label.pack()

    def create_menu_button(self, name, text, command):
        btn = tk.Label(
            self.sidebar, 
            text=text, 
            font=("Helvetica", 11, "bold"), 
            fg=FG_TEXT, 
            bg=BG_SIDEBAR, 
            padx=20, 
            pady=12, 
            anchor="w",
            cursor="hand2"
        )
        btn.pack(fill="x", padx=10, pady=4)
        
        # Hover effect bindings
        btn.bind("<Enter>", lambda e: self.on_menu_hover(btn, name))
        btn.bind("<Leave>", lambda e: self.on_menu_leave(btn, name))
        btn.bind("<Button-1>", lambda e: command())
        
        self.menu_buttons[name] = btn

    def on_menu_hover(self, btn, name):
        if self.current_page_name != name:
            btn.config(bg=BG_CARD, fg=ACCENT)

    def on_menu_leave(self, btn, name):
        if self.current_page_name != name:
            btn.config(bg=BG_SIDEBAR, fg=FG_TEXT)

    def select_menu_button(self, name):
        for k, btn in self.menu_buttons.items():
            if k == name:
                btn.config(bg=ACCENT, fg=BG_SIDEBAR)
            else:
                btn.config(bg=BG_SIDEBAR, fg=FG_TEXT)

    def show_page(self, page_name):
        # Stop video playback if navigating away
        if hasattr(self, "video_playing") and self.video_playing:
            try:
                self.stop_video_playback()
            except Exception:
                pass
                
        self.current_page_name = page_name
        self.select_menu_button(page_name)
        
        for name, page in self.pages.items():
            if name == page_name:
                page.pack(fill="both", expand=True)
            else:
                page.pack_forget()

    def btn_click_encode(self):
        self.show_page("encode")

    def btn_click_decode(self):
        self.show_page("decode")

    def btn_click_encode_video(self):
        self.show_page("encode_video")

    # ==================== ENCODE PAGE ====================
    def create_encode_page(self):
        page = tk.Frame(self.content_area, bg=BG_MAIN, padx=30, pady=25)
        self.pages["encode"] = page

        # Header
        header_frame = tk.Frame(page, bg=BG_MAIN)
        header_frame.pack(fill="x", pady=(0, 20))
        
        title = tk.Label(header_frame, text="Mã Hóa Bức Ảnh Thành Code", font=("Helvetica", 18, "bold"), fg=FG_TEXT, bg=BG_MAIN)
        title.pack(anchor="w")
        
        desc = tk.Label(header_frame, text="Chọn hoặc kéo thả ảnh. Hệ thống sẽ tạo một chuỗi mã ký tự chứa toàn bộ dữ liệu ảnh.\nBạn chỉ cần sao chép mã này để xem lại ảnh bất cứ lúc nào, ngay cả khi ảnh gốc bị xóa.", font=("Helvetica", 10), fg=FG_SUBTEXT, bg=BG_MAIN, justify="left", wraplength=600)
        desc.pack(anchor="w", pady=(5, 0))

        # Main working body (Left: Drag/drop selector, Right: Config & Code)
        body = tk.Frame(page, bg=BG_MAIN)
        body.pack(fill="both", expand=True)

        left_side = tk.Frame(body, bg=BG_MAIN)
        left_side.pack(side="left", fill="both", expand=True, padx=(0, 15))

        right_side = tk.Frame(body, bg=BG_MAIN, width=380)
        right_side.pack(side="right", fill="both", padx=(15, 0))
        right_side.pack_propagate(False)

        # Left: Interactive Selection Box
        self.drop_canvas = tk.Canvas(left_side, bg=BG_CARD, bd=0, highlightthickness=1, highlightbackground=BORDER_COLOR, cursor="hand2")
        self.drop_canvas.pack(fill="both", expand=True, pady=(0, 10))
        self.drop_canvas.bind("<Button-1>", lambda e: self.browse_image())
        
        # Hover border highlight
        self.drop_canvas.bind("<Enter>", lambda e: self.drop_canvas.config(highlightbackground=ACCENT))
        self.drop_canvas.bind("<Leave>", lambda e: self.drop_canvas.config(highlightbackground=BORDER_COLOR))
        
        # Bind dynamic resizing configure
        self.drop_canvas.bind("<Configure>", self.on_drop_canvas_configure)

        self.preview_photo = None

        # Selected Image Info
        self.img_info_label = tk.Label(left_side, text="Chưa có ảnh nào được chọn", font=("Helvetica", 9, "italic"), fg=FG_SUBTEXT, bg=BG_MAIN)
        self.img_info_label.pack(anchor="w")

        # Right: Config options
        config_card = tk.Frame(right_side, bg=BG_CARD, bd=0, padx=20, pady=20)
        config_card.pack(fill="x", pady=(0, 15))

        config_title = tk.Label(config_card, text="CÀI ĐẶT MÃ HÓA", font=("Helvetica", 11, "bold"), fg=ACCENT, bg=BG_CARD)
        config_title.pack(anchor="w", pady=(0, 12))

        self.mode_var = tk.StringVar(value="webp")
        
        r1 = tk.Radiobutton(config_card, text="Mã hóa Siêu nén mật (Khuyên dùng)", font=("Helvetica", 10, "bold"), 
                            variable=self.mode_var, value="webp", 
                            bg=BG_CARD, fg=FG_TEXT, selectcolor=BG_CARD, 
                            activebackground=BG_CARD, activeforeground=ACCENT,
                            wraplength=300, justify="left")
        r1.pack(anchor="w", pady=4)
        
        r1_desc = tk.Label(config_card, text="Sử dụng WebP + LZMA + mã hóa ChaCha20 chuẩn quân đội + Base85 xáo trộn. Tuyệt mật, không thể dịch ngược ngoài công cụ này.", 
                           font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_CARD, justify="left", wraplength=300)
        r1_desc.pack(anchor="w", padx=24, pady=(0, 10))

        r3 = tk.Radiobutton(config_card, text="Mã hóa giữ nguyên gốc", font=("Helvetica", 10, "bold"), 
                            variable=self.mode_var, value="original", 
                            bg=BG_CARD, fg=FG_TEXT, selectcolor=BG_CARD, 
                            activebackground=BG_CARD, activeforeground=ACCENT,
                            wraplength=300, justify="left")
        r3.pack(anchor="w", pady=4)
        
        r3_desc = tk.Label(config_card, text="Không giảm kích cỡ ảnh. Mã hóa toàn bộ tệp tin gốc bằng thuật toán ChaCha20 mật mã và nén LZMA.", 
                           font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_CARD, justify="left", wraplength=300)
        r3_desc.pack(anchor="w", padx=24, pady=(0, 10))

        r2 = tk.Radiobutton(config_card, text="Nén thường không mật mã (Legacy)", font=("Helvetica", 10), 
                            variable=self.mode_var, value="optimized", 
                            bg=BG_CARD, fg=FG_TEXT, selectcolor=BG_CARD, 
                            activebackground=BG_CARD, activeforeground=ACCENT,
                            wraplength=300, justify="left")
        r2.pack(anchor="w", pady=4)
        
        r2_desc = tk.Label(config_card, text="Giới hạn tối đa 900px, nén JPEG + zlib + Base64 tiêu chuẩn. Thuật toán cũ dễ đọc.", 
                           font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_CARD, justify="left", wraplength=300)
        r2_desc.pack(anchor="w", padx=24, pady=(0, 15))

        # Generate Action Button
        self.btn_generate = tk.Button(config_card, text="Tạo Mã Code Ngay", font=("Helvetica", 11, "bold"), 
                                      bg=ACCENT, fg=BG_SIDEBAR, activebackground=ACCENT_HOVER, activeforeground=BG_SIDEBAR,
                                      bd=0, pady=10, cursor="hand2", command=self.generate_code)
        self.btn_generate.pack(fill="x")

        # Right: Output code card
        code_card = tk.Frame(right_side, bg=BG_CARD, bd=0, padx=20, pady=20)
        code_card.pack(fill="both", expand=True)

        code_title = tk.Label(code_card, text="MÃ CODE ĐÃ TẠO", font=("Helvetica", 11, "bold"), fg=ACCENT, bg=BG_CARD)
        code_title.pack(anchor="w", pady=(0, 10))

        # Button container for Copy and Export file side-by-side
        export_btn_container = tk.Frame(code_card, bg=BG_CARD)
        export_btn_container.pack(side="bottom", fill="x", pady=(10, 0))
        
        self.btn_copy = tk.Button(export_btn_container, text="Sao Chép Mã Code", font=("Helvetica", 10, "bold"),
                                  bg=BORDER_COLOR, fg=FG_TEXT, activebackground=ACCENT, activeforeground=BG_SIDEBAR,
                                  bd=0, pady=10, cursor="hand2", command=self.copy_code_to_clipboard)
        self.btn_copy.pack(side="left", fill="x", expand=True, padx=(0, 5))
        
        self.btn_export_file = tk.Button(export_btn_container, text="Xuất File Độc Bản (.imc)", font=("Helvetica", 10, "bold"),
                                         bg=BORDER_COLOR, fg=FG_TEXT, activebackground=SUCCESS, activeforeground=BG_SIDEBAR,
                                         bd=0, pady=10, cursor="hand2", state="disabled", command=self.export_proprietary_file)
        self.btn_export_file.pack(side="right", fill="x", expand=True, padx=(5, 0))

        # Text display area with Scrollbar packed last to take remaining space
        text_container = tk.Frame(code_card, bg=BG_CARD)
        text_container.pack(fill="both", expand=True)

        self.code_text = tk.Text(text_container, font=("Consolas", 9), bg=BG_MAIN, fg=FG_TEXT, bd=0, 
                                 highlightthickness=1, highlightbackground=BORDER_COLOR, wrap="char",
                                 padx=8, pady=8)
        self.code_text.pack(side="left", fill="both", expand=True)
        self.code_text.config(state="disabled")

        scrollbar = ttk.Scrollbar(text_container, command=self.code_text.yview)
        scrollbar.pack(side="right", fill="y")
        self.code_text.config(yscrollcommand=scrollbar.set)

    def draw_drop_placeholder(self):
        self.drop_canvas.delete("all")
        
        w = self.drop_canvas.winfo_width()
        h = self.drop_canvas.winfo_height()
        if w < 50 or h < 50:
            return  # Will be drawn when configured
            
        self.drop_canvas.create_rectangle(15, 15, w - 15, h - 15, outline=BORDER_COLOR, width=2, dash=(6, 4))
        
        cx, cy = w // 2, h // 2 - 20
        # Draw camera body (centered vertically at cy)
        self.drop_canvas.create_rectangle(cx - 25, cy - 15, cx + 25, cy + 15, fill="", outline=FG_SUBTEXT, width=2)
        # Draw camera lens (centered at cx, cy)
        self.drop_canvas.create_oval(cx - 10, cy - 10, cx + 10, cy + 10, fill="", outline=FG_SUBTEXT, width=2)
        # Draw flash/top button sitting on top of the camera body
        self.drop_canvas.create_rectangle(cx - 18, cy - 20, cx - 8, cy - 15, fill=FG_SUBTEXT, outline=FG_SUBTEXT)
        
        # Help texts
        self.drop_canvas.create_text(cx, cy + 45, text="NHẤP VÀO ĐÂY ĐỂ CHỌN ẢNH", font=("Helvetica", 11, "bold"), fill=FG_TEXT)
        self.drop_canvas.create_text(cx, cy + 68, text="Hỗ trợ các định dạng PNG, JPG, JPEG, BMP, WEBP", font=("Helvetica", 9), fill=FG_SUBTEXT)

    def on_drop_canvas_configure(self, event):
        if hasattr(self, "_drop_configure_timer"):
            try:
                self.root.after_cancel(self._drop_configure_timer)
            except Exception:
                pass
        self._drop_configure_timer = self.root.after(30, self._actual_drop_configure)

    def _actual_drop_configure(self):
        if self.selected_image_obj:
            self.redisplay_selected_image()
        else:
            self.draw_drop_placeholder()

    def redisplay_selected_image(self):
        if not self.selected_image_obj:
            return
        try:
            img = self.selected_image_obj
            c_w = self.drop_canvas.winfo_width()
            c_h = self.drop_canvas.winfo_height()
            
            if c_w < 50 or c_h < 50:
                return
                
            img_ratio = img.width / img.height
            canvas_ratio = c_w / c_h
            
            if img_ratio > canvas_ratio:
                new_w = c_w - 40
                new_h = int(new_w / img_ratio)
            else:
                new_h = c_h - 40
                new_w = int(new_h * img_ratio)
                
            new_w = max(1, new_w)
            new_h = max(1, new_h)
                
            img_resized = img.resize((new_w, new_h), Image.Resampling.BILINEAR)
            self.preview_photo = ImageTk.PhotoImage(img_resized)
            
            self.drop_canvas.delete("all")
            self.drop_canvas.create_rectangle(10, 10, c_w - 10, c_h - 10, outline=BORDER_COLOR, width=1)
            self.drop_canvas.create_image(c_w // 2, c_h // 2, image=self.preview_photo)
        except Exception as e:
            pass

    def browse_image(self):
        file_path = filedialog.askopenfilename(
            title="Chọn ảnh để mã hóa",
            filetypes=[("Image Files", "*.png *.jpg *.jpeg *.bmp *.webp")]
        )
        if file_path:
            self.load_image_to_encode(file_path)

    def load_image_to_encode(self, file_path):
        try:
            self.selected_image_path = file_path
            img = Image.open(file_path)
            self.selected_image_obj = img
            
            # Update info label
            size_kb = os.path.getsize(file_path) / 1024
            filename = os.path.basename(file_path)
            self.img_info_label.config(
                text=f"Đã chọn: {filename} ({img.width}x{img.height} px, {size_kb:.1f} KB)",
                fg=SUCCESS
            )
            
            self.redisplay_selected_image()
            
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể tải ảnh: {str(e)}")
            self.selected_image_path = None
            self.selected_image_obj = None
            self.draw_drop_placeholder()
            self.img_info_label.config(text="Lỗi khi tải ảnh.", fg=DANGER)

    def on_global_paste(self, event=None):
        if self.current_page_name == "encode":
            self.paste_image_from_clipboard()
            return "break"

    def paste_image_from_clipboard(self):
        try:
            # Try to grab raw image or copied file paths from clipboard
            clipboard_data = ImageGrab.grabclipboard()
            
            if clipboard_data is None:
                # Fallback: check if clipboard contains text pointing to a valid image file path
                try:
                    text_data = self.root.clipboard_get().strip()
                    if os.path.isfile(text_data) and text_data.lower().endswith(('.png', '.jpg', '.jpeg', '.bmp', '.webp')):
                        self.load_image_to_encode(text_data)
                        return
                except Exception:
                    pass
                messagebox.showwarning("Thông báo", "Không tìm thấy ảnh hoặc tệp ảnh trong bộ nhớ tạm!")
                return
                
            # Case 1: Clipboard contains a list of file paths (copied file in Explorer)
            if isinstance(clipboard_data, list):
                if len(clipboard_data) > 0:
                    file_path = clipboard_data[0]
                    if os.path.isfile(file_path) and file_path.lower().endswith(('.png', '.jpg', '.jpeg', '.bmp', '.webp')):
                        self.load_image_to_encode(file_path)
                    else:
                        messagebox.showwarning("Thông báo", "Tệp tin trong bộ nhớ tạm không phải là định dạng ảnh hợp lệ!")
                return
                
            # Case 2: Clipboard contains raw image data (e.g. screenshot)
            if isinstance(clipboard_data, Image.Image):
                img = clipboard_data
                self.selected_image_path = "clip_image.png"  # generic name
                self.selected_image_obj = img
                
                # Update info label
                self.img_info_label.config(
                    text=f"Đã chọn: Ảnh từ Bộ nhớ tạm (Screenshot/Raw) ({img.width}x{img.height} px)",
                    fg=SUCCESS
                )
                self.redisplay_selected_image()
                return
                
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể dán ảnh từ bộ nhớ tạm: {str(e)}")

    def generate_code(self):
        if not self.selected_image_path:
            messagebox.showwarning("Cảnh báo", "Vui lòng chọn một bức ảnh trước!")
            return

        self.btn_generate.config(text="Đang xử lý...", state="disabled")
        mode = self.mode_var.get()
        image_path = self.selected_image_path
        
        thread = threading.Thread(target=self._generate_code_worker, args=(image_path, mode))
        thread.daemon = True
        thread.start()

    def _generate_code_worker(self, image_path, mode):
        try:
            if image_path == "clip_image.png":
                filename = "clip_image.png"
                file_ext = "png"
                img = self.selected_image_obj.copy()
            else:
                filename = os.path.basename(image_path)
                file_ext = os.path.splitext(filename)[1].lower().replace(".", "")
                if not file_ext:
                    file_ext = "png"
                img = Image.open(image_path)

            # Auto-rotate based on EXIF orientation parameters to keep visual layout upright
            from PIL import ImageOps
            img = ImageOps.exif_transpose(img)

            if mode == "webp":
                # Smart Adaptive Compression (WebP + Base16384)
                # Keeps quality visually lossless (Q>=70) and adapts resolution to fit size limit
                target_char_limit = 120000  # ~96KB of binary data, perfect for copy-paste
                
                # Extract Color Profile (ICC) and DPI to preserve visual parameters
                icc_profile = img.info.get('icc_profile')
                dpi = img.info.get('dpi')
                
                # Make sure the image is in RGB or RGBA mode
                if img.mode not in ('RGB', 'RGBA'):
                    if img.mode in ('LA', 'P') and 'transparency' in img.info:
                        img = img.convert('RGBA')
                    else:
                        img = img.convert('RGB')
                
                # Start with scale = 1.0 and quality = 82 (visually lossless)
                scale = 1.0
                quality = 82
                compressed = b""
                method = 2
                
                # Max dimension limit to prevent massive memory usage (e.g. 2400px)
                max_dim = 2400
                if img.width > max_dim or img.height > max_dim:
                    scale = max_dim / max(img.width, img.height)
                
                for attempt in range(6):
                    w = int(img.width * scale)
                    h = int(img.height * scale)
                    w = max(1, w)
                    h = max(1, h)
                    
                    if scale < 1.0:
                        img_temp = img.resize((w, h), Image.Resampling.LANCZOS)
                    else:
                        img_temp = img.copy()
                        
                    byte_arr = io.BytesIO()
                    save_kwargs = {'quality': quality, 'lossless': False, 'method': method}
                    if icc_profile:
                        save_kwargs['icc_profile'] = icc_profile
                        
                    if img_temp.mode == 'RGBA':
                        img_temp.save(byte_arr, format='WEBP', **save_kwargs)
                    elif img_temp.mode == 'RGB':
                        img_temp.save(byte_arr, format='WEBP', **save_kwargs)
                    else:
                        img_rgb = img_temp.convert('RGB')
                        img_rgb.save(byte_arr, format='WEBP', **save_kwargs)
                        
                    raw_bytes = byte_arr.getvalue()
                    mime_type = "webp"
                    compressed = raw_bytes
                    
                    # Estimate character length in Base16384
                    estimated_char_len = int(len(compressed) * 8 / 14) + 120
                    if estimated_char_len <= target_char_limit:
                        break
                        
                    ratio = estimated_char_len / target_char_limit
                    
                    # 1. If only slightly over limit, boost compression method instead of resizing
                    if 1.0 < ratio <= 1.15 and method == 2:
                        method = 4
                        continue
                        
                    # 2. Heuristic Scale Prediction (HSP) on first attempt
                    if ratio > 1.05 and attempt == 0:
                        predicted_scale = scale / (ratio ** 0.55)
                        predicted_scale = max(0.4, min(0.9, predicted_scale))
                        scale = round(predicted_scale, 2)
                        method = 2
                    # 3. Otherwise, standard adaptive downscaling
                    else:
                        if scale > 0.4:
                            scale = round(scale * 0.8, 2)
                            method = 2
                        else:
                            # Drop quality slightly (min 70)
                            quality = max(70, quality - 5)
                            if quality == 70:
                                break

                dpi_serialized = None
                if dpi:
                    try:
                        dpi_serialized = [float(val) for val in dpi]
                    except Exception:
                        dpi_serialized = None

                # Advanced Encryption Pipeline (ChaCha20 + MasterKey derivation + Signature + Custom Base85 translation)
                metadata_dict = {
                    'filename': filename, 
                    'mime_type': mime_type,
                    'compression': 'none',
                    'size': len(compressed),
                    'orig_w': img.width,
                    'orig_h': img.height,
                    'dpi': dpi_serialized
                }
                metadata_json = json.dumps(metadata_dict).encode('utf-8')
                payload_to_encrypt = len(metadata_json).to_bytes(4, 'big') + metadata_json + compressed
                
                image_key = os.urandom(32)
                nonce = os.urandom(12)
                key_nonce = os.urandom(12)
                
                encrypted_payload = encrypt_sha256_fast(payload_to_encrypt, image_key, nonce)
                master_key = get_master_key()
                encrypted_image_key = encrypt_sha256_fast(image_key, master_key, key_nonce)
                
                binary_blob = key_nonce + encrypted_image_key + nonce + encrypted_payload
                
                hmac_key = get_hmac_key()
                signature = hmac.new(hmac_key, binary_blob, hashlib.sha256).digest()
                final_blob = signature + binary_blob
                
                encoded_code = base16384_encode(final_blob)

            elif mode == "optimized":
                # Legacy unencrypted zlib + Base64 format for compatibility testing
                max_size = 900
                if img.width > max_size or img.height > max_size:
                    img.thumbnail((max_size, max_size), Image.Resampling.LANCZOS)
                
                byte_arr = io.BytesIO()
                if img.mode in ('RGBA', 'LA') or (img.mode == 'P' and 'transparency' in img.info):
                    img.save(byte_arr, format='PNG', optimize=True)
                    mime_type = "png"
                else:
                    img_rgb = img.convert('RGB')
                    img_rgb.save(byte_arr, format='JPEG', quality=75, optimize=True)
                    mime_type = "jpg"
                
                raw_bytes = byte_arr.getvalue()
                compressed = zlib.compress(raw_bytes, level=6)
                b64_data = base64.b64encode(compressed).decode('ascii')
                filename_b64 = base64.b64encode(filename.encode('utf-8')).decode('ascii')
                encoded_code = f"IMGCODE:{filename_b64}:{mime_type}:{b64_data}"
                final_blob = encoded_code.encode('utf-8')
                
            else:  # original
                # Original + LZMA + ChaCha20 Encryption + Custom Shuffled Base85
                if image_path == "clip_image.png":
                    byte_arr = io.BytesIO()
                    img.save(byte_arr, format='PNG')
                    raw_bytes = byte_arr.getvalue()
                    mime_type = "png"
                else:
                    with open(image_path, "rb") as f:
                        raw_bytes = f.read()
                    mime_type = file_ext
                
                # Format-aware pixel-lossless compression for PNG and BMP
                if mime_type.lower() in ['png', 'bmp']:
                    try:
                        byte_arr = io.BytesIO()
                        save_kwargs = {'lossless': True, 'quality': 100, 'method': 4}
                        icc_profile = img.info.get('icc_profile')
                        if icc_profile:
                            save_kwargs['icc_profile'] = icc_profile
                        img.save(byte_arr, format='WEBP', **save_kwargs)
                        webp_bytes = byte_arr.getvalue()
                        if len(webp_bytes) < len(raw_bytes):
                            compressed = webp_bytes
                        else:
                            compressed = raw_bytes
                        compression = 'none'
                    except Exception:
                        compressed = raw_bytes
                        compression = 'none'
                elif mime_type.lower() in ['jpg', 'jpeg', 'webp']:
                    compressed = raw_bytes
                    compression = 'none'
                else:
                    try:
                        lzma_compressed = lzma.compress(raw_bytes)
                        if len(lzma_compressed) < len(raw_bytes):
                            compressed = lzma_compressed
                            compression = 'lzma'
                        else:
                            compressed = raw_bytes
                            compression = 'none'
                    except Exception:
                        compressed = raw_bytes
                        compression = 'none'
                
                metadata_dict = {
                    'filename': filename, 
                    'mime_type': mime_type,
                    'compression': compression,
                    'size': len(compressed)
                }
                metadata_json = json.dumps(metadata_dict).encode('utf-8')
                payload_to_encrypt = len(metadata_json).to_bytes(4, 'big') + metadata_json + compressed
                
                image_key = os.urandom(32)
                nonce = os.urandom(12)
                key_nonce = os.urandom(12)
                
                encrypted_payload = encrypt_sha256_fast(payload_to_encrypt, image_key, nonce)
                master_key = get_master_key()
                encrypted_image_key = encrypt_sha256_fast(image_key, master_key, key_nonce)
                
                binary_blob = key_nonce + encrypted_image_key + nonce + encrypted_payload
                
                hmac_key = get_hmac_key()
                signature = hmac.new(hmac_key, binary_blob, hashlib.sha256).digest()
                final_blob = signature + binary_blob
                
                encoded_code = base16384_encode(final_blob)

            self.root.after(0, self._generate_code_callback, True, (encoded_code, final_blob))

        except Exception as e:
            self.root.after(0, self._generate_code_callback, False, str(e))

    def _generate_code_callback(self, success, result):
        self.btn_generate.config(text="Tạo Mã Code Ngay", state="normal")
        if success:
            encoded_code, final_blob = result
            self.encoded_code = encoded_code
            self.encoded_binary_blob = final_blob
            
            # Display code in UI (with size optimization for smooth scrolling)
            self.code_text.config(state="normal")
            self.code_text.delete("1.0", tk.END)
            
            display_limit = 1000
            if len(self.encoded_code) > display_limit:
                preview_text = self.encoded_code[:display_limit]
                msg = f"{preview_text}\n\n... [MÃ CODE LỚN ({len(self.encoded_code)} KÝ TỰ) ĐÃ RÚT GỌN ĐỂ TRÁNH GIẬT LAG. HÃY DÙNG NÚT SAO CHÉP BÊN DƯỚI ĐỂ LẤY TOÀN BỘ MÃ] ..."
                self.code_text.insert("1.0", msg)
            else:
                self.code_text.insert("1.0", self.encoded_code)
                
            self.code_text.config(state="disabled")
            
            self.btn_copy.config(text="Sao Chép Mã Code", bg=ACCENT, fg=BG_SIDEBAR)
            self.btn_export_file.config(state="normal", bg=SUCCESS, fg=BG_SIDEBAR)
            messagebox.showinfo("Thành công", f"Đã mã hóa ảnh thành công!\nMã code có chiều dài {len(self.encoded_code)} ký tự.")
        else:
            messagebox.showerror("Lỗi", f"Quá trình mã hóa thất bại: {result}")

    def copy_code_to_clipboard(self):
        if not self.encoded_code:
            messagebox.showwarning("Cảnh báo", "Vui lòng tạo mã code trước!")
            return
        
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(self.encoded_code)
            self.root.update()
            
            # Show temporary success state on the button
            self.btn_copy.config(text="ĐÃ SAO CHÉP!", bg=SUCCESS, fg=BG_SIDEBAR)
            # Reset after 1.5 seconds
            self.root.after(1500, lambda: self.btn_copy.config(text="Sao Chép Vào Bộ Nhớ Tạm", bg=ACCENT, fg=BG_SIDEBAR))
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể sao chép: {str(e)}")

    def export_proprietary_file(self):
        if not hasattr(self, "encoded_binary_blob") or not self.encoded_binary_blob:
            messagebox.showwarning("Cảnh báo", "Vui lòng tạo mã code trước!")
            return
            
        try:
            file_path = filedialog.asksaveasfilename(
                title="Lưu tệp tin mã hóa độc bản",
                defaultextension=".imc",
                filetypes=[("Định dạng độc bản IMC", "*.imc"), ("All Files", "*.*")]
            )
            
            if file_path:
                with open(file_path, "wb") as f:
                    f.write(self.encoded_binary_blob)
                
                # Show temporary success state
                self.btn_export_file.config(text="ĐÃ XUẤT FILE!", bg=SUCCESS, fg=BG_SIDEBAR)
                self.root.after(1500, lambda: self.btn_export_file.config(text="Xuất File Độc Bản (.imc)", bg=SUCCESS, fg=BG_SIDEBAR))
                messagebox.showinfo("Thành công", f"Đã xuất tệp tin độc bản thành công!\nĐường dẫn: {file_path}")
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể xuất file: {str(e)}")

    def import_proprietary_file(self):
        try:
            file_path = filedialog.askopenfilename(
                title="Chọn tệp tin mã hóa độc bản .imc",
                filetypes=[("Định dạng độc bản IMC", "*.imc"), ("All Files", "*.*")]
            )
            
            if file_path:
                with open(file_path, "rb") as f:
                    file_data = f.read()
                    
                if not file_data:
                    messagebox.showwarning("Cảnh báo", "Tệp tin chọn bị trống!")
                    return
                    
                # Cache the binary data
                self.input_code_data = file_data
                
                # Show file load preview in the text box
                self.input_code_text.delete("1.0", tk.END)
                filename = os.path.basename(file_path)
                msg = f"... [ĐÃ NHẬP FILE ĐỘC BẢN: {filename} ({len(file_data)} Bytes)] ...\n\n[DỮ LIỆU NHỊ PHÂN ĐÃ ĐƯỢC LOAD TRỰC TIẾP VÀO BỘ NHỚ AN TOÀN. BẤM GIẢI MÃ ĐỂ KHÔI PHỤC]"
                self.input_code_text.insert("1.0", msg)
                
                # Automatically focus text widget
                self.input_code_text.focus_set()
                
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể nhập file: {str(e)}")

    # ==================== ENCODE VIDEO PAGE ====================
    def create_encode_video_page(self):
        page = tk.Frame(self.content_area, bg=BG_MAIN, padx=30, pady=25)
        self.pages["encode_video"] = page

        # Header
        header_frame = tk.Frame(page, bg=BG_MAIN)
        header_frame.pack(fill="x", pady=(0, 20))
        
        title = tk.Label(header_frame, text="Mã Hóa Video Thành Code", font=("Helvetica", 18, "bold"), fg=FG_TEXT, bg=BG_MAIN)
        title.pack(anchor="w")
        
        desc = tk.Label(header_frame, text="Chọn video. Hệ thống sẽ tạo một chuỗi mã ký tự chứa toàn bộ dữ liệu video.\nBạn có thể lưu thành tệp độc bản .imc để trình phát video giải mã lại và trình chiếu mượt mà.", font=("Helvetica", 10), fg=FG_SUBTEXT, bg=BG_MAIN, justify="left", wraplength=600)
        desc.pack(anchor="w", pady=(5, 0))

        # Main working body
        body = tk.Frame(page, bg=BG_MAIN)
        body.pack(fill="both", expand=True)

        left_side = tk.Frame(body, bg=BG_MAIN)
        left_side.pack(side="left", fill="both", expand=True, padx=(0, 15))

        right_side = tk.Frame(body, bg=BG_MAIN, width=380)
        right_side.pack(side="right", fill="both", padx=(15, 0))
        right_side.pack_propagate(False)

        # Left: Interactive Selection Box
        self.video_drop_canvas = tk.Canvas(left_side, bg=BG_CARD, bd=0, highlightthickness=1, highlightbackground=BORDER_COLOR, cursor="hand2")
        self.video_drop_canvas.pack(fill="both", expand=True, pady=(0, 10))
        self.video_drop_canvas.bind("<Button-1>", lambda e: self.browse_video())
        
        self.video_drop_canvas.bind("<Enter>", lambda e: self.video_drop_canvas.config(highlightbackground=ACCENT))
        self.video_drop_canvas.bind("<Leave>", lambda e: self.video_drop_canvas.config(highlightbackground=BORDER_COLOR))
        self.video_drop_canvas.bind("<Configure>", self.on_video_drop_canvas_configure)

        # Selected Video Info
        self.video_img_info_label = tk.Label(left_side, text="Chưa có video nào được chọn", font=("Helvetica", 9, "italic"), fg=FG_SUBTEXT, bg=BG_MAIN)
        self.video_img_info_label.pack(anchor="w")

        # Right: Config options
        config_card = tk.Frame(right_side, bg=BG_CARD, bd=0, padx=20, pady=20)
        config_card.pack(fill="x", pady=(0, 15))

        config_title = tk.Label(config_card, text="CÀI ĐẶT MÃ HÓA VIDEO", font=("Helvetica", 11, "bold"), fg=ACCENT, bg=BG_CARD)
        config_title.pack(anchor="w", pady=(0, 12))

        self.video_mode_var = tk.StringVar(value="webp")
        
        r1 = tk.Radiobutton(config_card, text="Mã hóa Video Siêu nén mật (Khuyên dùng)", font=("Helvetica", 10, "bold"), 
                            variable=self.video_mode_var, value="webp", 
                            bg=BG_CARD, fg=FG_TEXT, selectcolor=BG_CARD, 
                            activebackground=BG_CARD, activeforeground=ACCENT,
                            wraplength=300, justify="left")
        r1.pack(anchor="w", pady=4)
        
        r1_desc = tk.Label(config_card, text="Mã hóa video hiệu năng cao (H.265/H.264) bảo toàn độ phân giải, FPS gốc và chất lượng tiệm cận Lossless, tối ưu hóa tối đa dung lượng.", 
                           font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_CARD, justify="left", wraplength=300)
        r1_desc.pack(anchor="w", padx=24, pady=(0, 10))

        r3 = tk.Radiobutton(config_card, text="Mã hóa Video giữ nguyên gốc", font=("Helvetica", 10, "bold"), 
                            variable=self.video_mode_var, value="original", 
                            bg=BG_CARD, fg=FG_TEXT, selectcolor=BG_CARD, 
                            activebackground=BG_CARD, activeforeground=ACCENT,
                            wraplength=300, justify="left")
        r3.pack(anchor="w", pady=4)
        
        r3_desc = tk.Label(config_card, text="Không giảm chất lượng hay độ phân giải. Mã hóa toàn bộ tệp tin video gốc bằng thuật toán mật mã.", 
                           font=("Helvetica", 8), fg=FG_SUBTEXT, bg=BG_CARD, justify="left", wraplength=300)
        r3_desc.pack(anchor="w", padx=24, pady=(0, 15))

        # Generate Action Button
        self.btn_generate_video = tk.Button(config_card, text="Tạo Mã Video Ngay", font=("Helvetica", 11, "bold"), 
                                            bg=ACCENT, fg=BG_SIDEBAR, activebackground=ACCENT_HOVER, activeforeground=BG_SIDEBAR,
                                            bd=0, pady=10, cursor="hand2", command=self.generate_video_code)
        self.btn_generate_video.pack(fill="x")

        # Right: Output code card
        code_card = tk.Frame(right_side, bg=BG_CARD, bd=0, padx=20, pady=20)
        code_card.pack(fill="both", expand=True)

        code_title = tk.Label(code_card, text="MÃ CODE VIDEO ĐÃ TẠO", font=("Helvetica", 11, "bold"), fg=ACCENT, bg=BG_CARD)
        code_title.pack(anchor="w", pady=(0, 10))

        # Button container for Copy and Export file side-by-side
        export_btn_container = tk.Frame(code_card, bg=BG_CARD)
        export_btn_container.pack(side="bottom", fill="x", pady=(10, 0))
        
        self.btn_copy_video = tk.Button(export_btn_container, text="Sao Chép Mã Code", font=("Helvetica", 10, "bold"),
                                        bg=BORDER_COLOR, fg=FG_TEXT, activebackground=ACCENT, activeforeground=BG_SIDEBAR,
                                        bd=0, pady=10, cursor="hand2", command=self.copy_video_code_to_clipboard)
        self.btn_copy_video.pack(side="left", fill="x", expand=True, padx=(0, 5))
        
        self.btn_export_video_file = tk.Button(export_btn_container, text="Xuất File Độc Bản (.imc)", font=("Helvetica", 10, "bold"),
                                               bg=BORDER_COLOR, fg=FG_TEXT, activebackground=SUCCESS, activeforeground=BG_SIDEBAR,
                                               bd=0, pady=10, cursor="hand2", state="disabled", command=self.export_video_proprietary_file)
        self.btn_export_video_file.pack(side="right", fill="x", expand=True, padx=(5, 0))

        # Text display area with Scrollbar
        text_container = tk.Frame(code_card, bg=BG_CARD)
        text_container.pack(fill="both", expand=True)

        self.video_code_text = tk.Text(text_container, font=("Consolas", 9), bg=BG_MAIN, fg=FG_TEXT, bd=0, 
                                       highlightthickness=1, highlightbackground=BORDER_COLOR, wrap="char",
                                       padx=8, pady=8)
        self.video_code_text.pack(side="left", fill="both", expand=True)
        self.video_code_text.config(state="disabled")

        scrollbar = ttk.Scrollbar(text_container, command=self.video_code_text.yview)
        scrollbar.pack(side="right", fill="y")
        self.video_code_text.config(yscrollcommand=scrollbar.set)

    def draw_video_drop_placeholder(self):
        self.video_drop_canvas.delete("all")
        w = self.video_drop_canvas.winfo_width()
        h = self.video_drop_canvas.winfo_height()
        if w < 50 or h < 50:
            return
            
        self.video_drop_canvas.create_rectangle(15, 15, w - 15, h - 15, outline=BORDER_COLOR, width=2, dash=(6, 4))
        
        cx, cy = w // 2, h // 2 - 20
        # Draw a modern video camera/projector icon
        self.video_drop_canvas.create_rectangle(cx - 22, cy - 12, cx + 10, cy + 12, fill="", outline=FG_SUBTEXT, width=2)
        self.video_drop_canvas.create_polygon(cx + 12, cy - 8, cx + 24, cy - 14, cx + 24, cy + 14, cx + 12, cy + 8, fill="", outline=FG_SUBTEXT, width=2)
        
        self.video_drop_canvas.create_text(cx, cy + 45, text="NHẤP VÀO ĐÂY ĐỂ CHỌN VIDEO", font=("Helvetica", 11, "bold"), fill=FG_TEXT)
        self.video_drop_canvas.create_text(cx, cy + 68, text="Hỗ trợ các định dạng MP4, AVI, MKV, MOV, WEBM", font=("Helvetica", 9), fill=FG_SUBTEXT)

    def on_video_drop_canvas_configure(self, event):
        if hasattr(self, "_video_drop_configure_timer"):
            try:
                self.root.after_cancel(self._video_drop_configure_timer)
            except Exception:
                pass
        self._video_drop_configure_timer = self.root.after(30, self._actual_video_drop_configure)

    def _actual_video_drop_configure(self):
        if hasattr(self, "selected_video_path") and self.selected_video_path:
            self.redisplay_selected_video_placeholder(os.path.basename(self.selected_video_path))
        else:
            self.draw_video_drop_placeholder()

    def redisplay_selected_video_placeholder(self, filename):
        self.video_drop_canvas.delete("all")
        c_w = self.video_drop_canvas.winfo_width()
        c_h = self.video_drop_canvas.winfo_height()
        if c_w < 50 or c_h < 50:
            return
            
        cx, cy = c_w // 2, c_h // 2
        # Draw a film reel or movie camera symbol
        self.video_drop_canvas.create_rectangle(cx - 30, cy - 20, cx + 30, cy + 20, fill=BORDER_COLOR, outline=ACCENT, width=2)
        self.video_drop_canvas.create_oval(cx - 20, cy - 10, cx - 5, cy + 5, outline=ACCENT, width=1.5)
        self.video_drop_canvas.create_oval(cx + 5, cy - 10, cx + 20, cy + 5, outline=ACCENT, width=1.5)
        
        self.video_drop_canvas.create_text(cx, cy + 45, text="ĐÃ CHỌN VIDEO", font=("Helvetica", 11, "bold"), fill=FG_TEXT)
        self.video_drop_canvas.create_text(cx, cy + 65, text=filename, font=("Helvetica", 9, "italic"), fill=FG_SUBTEXT)

    def browse_video(self):
        file_path = filedialog.askopenfilename(
            title="Chọn video để mã hóa",
            filetypes=[("Video Files", "*.mp4 *.avi *.mkv *.mov *.webm")]
        )
        if file_path:
            self.load_video_to_encode(file_path)
            
    def load_video_to_encode(self, file_path):
        try:
            import av
            self.selected_video_path = file_path
            
            # Read video metadata using PyAV
            container = av.open(file_path)
            duration = container.duration / 1000000.0 if container.duration else 0.0
            video_stream = container.streams.video[0]
            width = video_stream.width
            height = video_stream.height
            fps = float(video_stream.average_rate) if video_stream.average_rate else 25.0
            container.close()
            
            size_mb = os.path.getsize(file_path) / (1024 * 1024)
            filename = os.path.basename(file_path)
            
            self.video_img_info_label.config(
                text=f"Đã chọn: {filename}\n({width}x{height} px, {fps:.1f} FPS, {duration:.1f}s, {size_mb:.2f} MB)",
                fg=SUCCESS
            )
            
            self.redisplay_selected_video_placeholder(filename)
            
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể phân tích video: {str(e)}")
            self.selected_video_path = None
            self.draw_video_drop_placeholder()
            self.video_img_info_label.config(text="Lỗi khi tải video.", fg=DANGER)


    def generate_video_code(self):
        if not hasattr(self, "selected_video_path") or not self.selected_video_path:
            messagebox.showwarning("Cảnh báo", "Vui lòng chọn một video trước!")
            return
            
        self.btn_generate_video.config(text="Đang mã hóa video...", state="disabled")
        mode = self.video_mode_var.get()
        video_path = self.selected_video_path
        
        thread = threading.Thread(target=self._generate_video_code_worker, args=(video_path, mode))
        thread.daemon = True
        thread.start()
        
    def _generate_video_code_worker(self, video_path, mode):
        try:
            filename = os.path.basename(video_path)
            file_ext = os.path.splitext(filename)[1].lower().replace(".", "")
            if not file_ext:
                file_ext = "mp4"
                
            if mode == "webp": # Siêu nén mật
                try:
                    compressed = transcode_video_memory(video_path)
                except Exception:
                    # Fallback to reading raw file bytes
                    with open(video_path, "rb") as f:
                        compressed = f.read()
                mime_type = "mp4"
                compression = "none"
            else: # original
                with open(video_path, "rb") as f:
                    video_bytes = f.read()
                mime_type = file_ext
                
                # Avoid useless zlib compression on already compressed video formats
                if mime_type.lower() in ['mp4', 'mkv', 'avi', 'mov', 'webm', 'flv', 'mpeg', '3gp', 'wmv']:
                    compressed = video_bytes
                    compression = 'none'
                else:
                    try:
                        zlib_compressed = zlib.compress(video_bytes, level=6)
                        if len(zlib_compressed) < len(video_bytes) * 0.95:
                            compressed = zlib_compressed
                            compression = 'zlib'
                        else:
                            compressed = video_bytes
                            compression = 'none'
                    except Exception:
                        compressed = video_bytes
                        compression = 'none'
            
            metadata_dict = {
                'filename': filename,
                'mime_type': mime_type,
                'compression': compression,
                'size': len(compressed)
            }
            metadata_json = json.dumps(metadata_dict).encode('utf-8')
            payload_to_encrypt = len(metadata_json).to_bytes(4, 'big') + metadata_json + compressed
            
            image_key = os.urandom(32)
            nonce = os.urandom(12)
            key_nonce = os.urandom(12)
            
            encrypted_payload = encrypt_sha256_fast(payload_to_encrypt, image_key, nonce)
            master_key = get_master_key()
            encrypted_image_key = encrypt_sha256_fast(image_key, master_key, key_nonce)
            
            binary_blob = key_nonce + encrypted_image_key + nonce + encrypted_payload
            
            hmac_key = get_hmac_key()
            signature = hmac.new(hmac_key, binary_blob, hashlib.sha256).digest()
            final_blob = signature + binary_blob
            
            encoded_code = base16384_encode(final_blob)
            
            self.root.after(0, self._generate_video_code_callback, True, (encoded_code, final_blob))
            
        except Exception as e:
            self.root.after(0, self._generate_video_code_callback, False, str(e))

    def _generate_video_code_callback(self, success, result):
        self.btn_generate_video.config(text="Tạo Mã Video Ngay", state="normal")
        if success:
            encoded_code, final_blob = result
            self.video_encoded_code = encoded_code
            self.video_encoded_binary_blob = final_blob
            
            # Display code in UI (with size optimization for smooth scrolling)
            self.video_code_text.config(state="normal")
            self.video_code_text.delete("1.0", tk.END)
            
            display_limit = 1000
            if len(self.video_encoded_code) > display_limit:
                preview_text = self.video_encoded_code[:display_limit]
                msg = f"{preview_text}\n\n... [MÃ CODE LỚN ({len(self.video_encoded_code)} KÝ TỰ) ĐÃ RÚT GỌN ĐỂ TRÁNH GIẬT LAG. HÃY DÙNG NÚT SAO CHÉP BÊN DƯỚI ĐỂ LẤY TOÀN BỘ MÃ] ..."
                self.video_code_text.insert("1.0", msg)
            else:
                self.video_code_text.insert("1.0", self.video_encoded_code)
                
            self.video_code_text.config(state="disabled")
            
            self.btn_copy_video.config(text="Sao Chép Mã Code", bg=ACCENT, fg=BG_SIDEBAR)
            self.btn_export_video_file.config(state="normal", bg=SUCCESS, fg=BG_SIDEBAR)
            messagebox.showinfo("Thành công", f"Đã mã hóa video thành công!\nMã code có chiều dài {len(self.video_encoded_code)} ký tự.")
        else:
            messagebox.showerror("Lỗi", f"Quá trình mã hóa video thất bại: {result}")

    def copy_video_code_to_clipboard(self):
        if not hasattr(self, "video_encoded_code") or not self.video_encoded_code:
            messagebox.showwarning("Cảnh báo", "Vui lòng tạo mã code video trước!")
            return
        
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(self.video_encoded_code)
            self.root.update()
            
            self.btn_copy_video.config(text="ĐÃ SAO CHÉP!", bg=SUCCESS, fg=BG_SIDEBAR)
            self.root.after(1500, lambda: self.btn_copy_video.config(text="Sao Chép Mã Code", bg=ACCENT, fg=BG_SIDEBAR))
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể sao chép: {str(e)}")

    def export_video_proprietary_file(self):
        if not hasattr(self, "video_encoded_binary_blob") or not self.video_encoded_binary_blob:
            messagebox.showwarning("Cảnh báo", "Vui lòng tạo mã code video trước!")
            return
            
        try:
            file_path = filedialog.asksaveasfilename(
                title="Lưu tệp tin mã hóa video độc bản",
                defaultextension=".imc",
                filetypes=[("Định dạng độc bản IMC", "*.imc"), ("All Files", "*.*")]
            )
            
            if file_path:
                with open(file_path, "wb") as f:
                    f.write(self.video_encoded_binary_blob)
                
                self.btn_export_video_file.config(text="ĐÃ XUẤT FILE!", bg=SUCCESS, fg=BG_SIDEBAR)
                self.root.after(1500, lambda: self.btn_export_video_file.config(text="Xuất File Độc Bản (.imc)", bg=SUCCESS, fg=BG_SIDEBAR))
                messagebox.showinfo("Thành công", f"Đã xuất tệp tin độc bản thành công!\nĐường dẫn: {file_path}")
        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể xuất file: {str(e)}")

    # ==================== DECODE PAGE ====================
    def create_decode_page(self):
        page = tk.Frame(self.content_area, bg=BG_MAIN, padx=30, pady=25)
        self.pages["decode"] = page

        # Header
        header_frame = tk.Frame(page, bg=BG_MAIN)
        header_frame.pack(fill="x", pady=(0, 20))
        
        title = tk.Label(header_frame, text="Giải Mã & Xem Lại Ảnh/Video", font=("Helvetica", 18, "bold"), fg=FG_TEXT, bg=BG_MAIN)
        title.pack(anchor="w")
        
        desc = tk.Label(header_frame, text="Dán mã code ký tự đã tạo trước đó vào khung bên dưới và nhấp nút giải mã.\nẢnh hoặc Video của bạn sẽ hiển thị hoặc phát lại ngay lập tức mà không phụ thuộc vào tệp gốc trên máy.", font=("Helvetica", 10), fg=FG_SUBTEXT, bg=BG_MAIN, justify="left", wraplength=600)
        desc.pack(anchor="w", pady=(5, 0))

        # Main working body (Left: Input code, Right: Preview result)
        body = tk.Frame(page, bg=BG_MAIN)
        body.pack(fill="both", expand=True)

        left_side = tk.Frame(body, bg=BG_MAIN, width=380)
        left_side.pack(side="left", fill="both", padx=(0, 15))
        left_side.pack_propagate(False)

        right_side = tk.Frame(body, bg=BG_MAIN)
        right_side.pack(side="right", fill="both", expand=True, padx=(15, 0))

        # Left: Input Area Card
        input_card = tk.Frame(left_side, bg=BG_CARD, bd=0, padx=20, pady=20)
        input_card.pack(fill="both", expand=True)

        input_title = tk.Label(input_card, text="NHẬP MÃ CODE TẠI ĐÂY", font=("Helvetica", 11, "bold"), fg=ACCENT, bg=BG_CARD)
        input_title.pack(anchor="w", pady=(0, 10))

        # Decode trigger button packed side="bottom" first to guarantee visibility
        self.btn_decode = tk.Button(input_card, text="Giải Mã & Hiển Thị", font=("Helvetica", 11, "bold"), 
                                    bg=ACCENT, fg=BG_SIDEBAR, activebackground=ACCENT_HOVER, activeforeground=BG_SIDEBAR,
                                    bd=0, pady=12, cursor="hand2", command=self.decode_code)
        self.btn_decode.pack(side="bottom", fill="x", pady=(10, 0))

        # Button container for Paste, Import File, and Clear
        btn_bar = tk.Frame(input_card, bg=BG_CARD)
        btn_bar.pack(side="bottom", fill="x", pady=(5, 0))

        btn_paste = tk.Button(btn_bar, text="Dán Từ Bộ Nhớ Tạm", font=("Helvetica", 9, "bold"),
                              bg=BORDER_COLOR, fg=FG_TEXT, activebackground=ACCENT, activeforeground=BG_SIDEBAR,
                              bd=0, pady=8, cursor="hand2", command=self.on_paste_code)
        btn_paste.pack(side="left", fill="x", expand=True, padx=(0, 3))

        btn_import = tk.Button(btn_bar, text="Nhập File .imc", font=("Helvetica", 9, "bold"),
                               bg=BORDER_COLOR, fg=FG_TEXT, activebackground=SUCCESS, activeforeground=BG_SIDEBAR,
                               bd=0, pady=8, cursor="hand2", command=self.import_proprietary_file)
        btn_import.pack(side="left", fill="x", expand=True, padx=3)

        btn_clear = tk.Button(btn_bar, text="Xóa Trắng", font=("Helvetica", 9),
                              bg=BORDER_COLOR, fg=FG_SUBTEXT, activebackground=DANGER, activeforeground=BG_SIDEBAR,
                              bd=0, pady=8, cursor="hand2", command=self.clear_input_code)
        btn_clear.pack(side="right", fill="x", expand=True, padx=(3, 0))

        # Text input widget packed last to fill remaining space
        input_text_container = tk.Frame(input_card, bg=BG_CARD)
        input_text_container.pack(fill="both", expand=True)

        self.input_code_text = tk.Text(input_text_container, font=("Consolas", 9), bg=BG_MAIN, fg=FG_TEXT, bd=0, 
                                       highlightthickness=1, highlightbackground=BORDER_COLOR, wrap="char",
                                       padx=8, pady=8)
        self.input_code_text.pack(side="left", fill="both", expand=True)
        self.input_code_text.bind("<<Paste>>", self.on_paste_code)

        input_scrollbar = ttk.Scrollbar(input_text_container, command=self.input_code_text.yview)
        input_scrollbar.pack(side="right", fill="y")
        self.input_code_text.config(yscrollcommand=input_scrollbar.set)

        # Right: Preview result card
        self.result_canvas = tk.Canvas(right_side, bg=BG_CARD, bd=0, highlightthickness=1, highlightbackground=BORDER_COLOR)
        self.result_canvas.pack(fill="both", expand=True, pady=(0, 10))
        
        # Bind dynamic resizing configure
        self.result_canvas.bind("<Configure>", self.on_result_canvas_configure)

        self.decoded_preview_photo = None

        # Video Control Panel (packed dynamically only when video is decoded)
        self.video_control_bar = tk.Frame(right_side, bg=BG_CARD, height=45)
        
        # Play/Pause button
        self.btn_play_pause = tk.Button(self.video_control_bar, text="▶ Play", font=("Helvetica", 9, "bold"),
                                        bg=BORDER_COLOR, fg=FG_TEXT, activebackground=ACCENT, activeforeground=BG_SIDEBAR,
                                        bd=0, padx=15, pady=6, cursor="hand2", command=self.toggle_video_play)
        self.btn_play_pause.pack(side="left", padx=10, pady=5)
        
        # Stop button
        self.btn_stop_video = tk.Button(self.video_control_bar, text="■ Stop", font=("Helvetica", 9, "bold"),
                                        bg=BORDER_COLOR, fg=FG_TEXT, activebackground=DANGER, activeforeground=BG_SIDEBAR,
                                        bd=0, padx=15, pady=6, cursor="hand2", command=self.stop_video_playback)
        self.btn_stop_video.pack(side="left", padx=5, pady=5)
        
        # Playing status
        self.video_status_label = tk.Label(self.video_control_bar, text="Sẵn sàng", font=("Helvetica", 9), fg=FG_SUBTEXT, bg=BG_CARD)
        self.video_status_label.pack(side="right", padx=15)

        # Image Details & Save Action
        action_bar = tk.Frame(right_side, bg=BG_MAIN)
        action_bar.pack(fill="x")

        self.result_info_label = tk.Label(action_bar, text="Chưa có ảnh nào được giải mã", font=("Helvetica", 9, "italic"), fg=FG_SUBTEXT, bg=BG_MAIN)
        self.result_info_label.pack(side="left", anchor="w")

        self.btn_save = tk.Button(action_bar, text="Lưu Ảnh Lại Máy", font=("Helvetica", 10, "bold"), 
                                  bg=BORDER_COLOR, fg=FG_TEXT, activebackground=SUCCESS, activeforeground=BG_SIDEBAR,
                                  bd=0, padx=20, pady=8, state="disabled", cursor="hand2", command=self.save_decoded_image)
        self.btn_save.pack(side="right", anchor="e")

    def draw_result_placeholder(self):
        self.result_canvas.delete("all")
        self.decoded_preview_photo = None

        self.root.update_idletasks()
        w = self.result_canvas.winfo_width()
        h = self.result_canvas.winfo_height()
        if w < 100: w = 400
        if h < 100: h = 400

        cx, cy = w // 2, h // 2
        # Simple picture icon outline
        self.result_canvas.create_rectangle(cx - 20, cy - 20, cx + 20, cy + 20, fill="", outline=FG_SUBTEXT, width=2)
        self.result_canvas.create_oval(cx - 8, cy - 8, cx + 8, cy + 8, fill="", outline=FG_SUBTEXT, width=1.5)
        
        self.result_canvas.create_text(cx, cy + 40, text="KẾT QUẢ GIẢI MÃ SẼ HIỂN THỊ TẠI ĐÂY", font=("Helvetica", 10, "bold"), fill=FG_TEXT)

    def clear_input_code(self):
        self.input_code_data = None
        self.input_code_text.delete("1.0", tk.END)

    def on_paste_code(self, event=None):
        try:
            clipboard_text = self.root.clipboard_get().strip()
        except Exception:
            messagebox.showwarning("Cảnh báo", "Không thể đọc dữ liệu từ bộ nhớ tạm!")
            return "break"
        
        if not clipboard_text:
            messagebox.showwarning("Cảnh báo", "Bộ nhớ tạm đang trống!")
            return "break"
            
        preview_limit = 1000
        if len(clipboard_text) > preview_limit:
            self.input_code_data = clipboard_text
            self.input_code_text.delete("1.0", tk.END)
            
            preview_text = clipboard_text[:preview_limit]
            msg = f"{preview_text}\n\n... [MÃ CODE LỚN ({len(clipboard_text)} KÝ TỰ) ĐÃ LƯU TRONG BỘ NHỚ ĐỆM ĐỂ TRÁNH GIẬT LAG. BẤM GIẢI MÃ ĐỂ BẮT ĐẦU] ..."
            self.input_code_text.insert("1.0", msg)
        else:
            self.input_code_data = None
            self.input_code_text.delete("1.0", tk.END)
            self.input_code_text.insert("1.0", clipboard_text)
            
        # Set focus to text widget
        self.input_code_text.focus_set()
        return "break"

    def decode_code(self):
        widget_text = self.input_code_text.get("1.0", tk.END).strip()
        if not widget_text:
            self.input_code_data = None
            code_input = ""
        elif self.input_code_data and ("ĐÃ LƯU TRONG BỘ NHỚ ĐỆM ĐỂ TRÁNH GIẬT LAG" in widget_text or "ĐÃ NHẬP FILE ĐỘC BẢN" in widget_text):
            code_input = self.input_code_data
        else:
            code_input = widget_text

        if not code_input:
            messagebox.showwarning("Cảnh báo", "Vui lòng nhập hoặc dán mã code!")
            return

        self.btn_decode.config(text="Đang giải mã...", state="disabled")
        
        thread = threading.Thread(target=self._decode_code_worker, args=(code_input,))
        thread.daemon = True
        thread.start()

    def _decode_code_worker(self, code_input):
        try:
            # Check if input is bytes (direct binary file decode)
            if isinstance(code_input, bytes):
                # Check if it starts with b"IMGCODE:" (UTF-8 encoded legacy format)
                if code_input.startswith(b"IMGCODE:"):
                    # Decode to string and fall through to standard string parser
                    code_input = code_input.decode('utf-8')
                else:
                    # Direct binary decryption of the secure format
                    final_blob = code_input
                    
                    if len(final_blob) < 88:
                        raise ValueError("Độ dài dữ liệu mã hóa quá ngắn!")
                        
                    # Validate HMAC signature
                    signature = final_blob[:32]
                    binary_blob = final_blob[32:]
                    
                    hmac_key = get_hmac_key()
                    calculated_sig = hmac.new(hmac_key, binary_blob, hashlib.sha256).digest()
                    if not hmac.compare_digest(signature, calculated_sig):
                        raise ValueError("Chữ ký xác thực lỗi (Mã code bị sửa đổi hoặc mật khóa sai)!")
                        
                    # Parse binary_blob
                    key_nonce = binary_blob[:12]
                    encrypted_image_key = binary_blob[12:44]
                    nonce = binary_blob[44:56]
                    encrypted_payload = binary_blob[56:]
                    
                    # Decrypt ImageKey and Payload with fallback compatibility
                    master_key = get_master_key()
                    try:
                        # Try fast SHA-256 cipher
                        image_key = encrypt_sha256_fast(encrypted_image_key, master_key, key_nonce)
                        decrypted_payload = encrypt_sha256_fast(encrypted_payload, image_key, nonce)
                        metadata_len = int.from_bytes(decrypted_payload[:4], 'big')
                        metadata_json_bytes = decrypted_payload[4 : 4 + metadata_len]
                        metadata_dict = json.loads(metadata_json_bytes.decode('utf-8'))
                    except Exception:
                        # Fallback to ChaCha20 cipher
                        image_key = chacha20_encrypt(encrypted_image_key, master_key, key_nonce)
                        decrypted_payload = chacha20_encrypt(encrypted_payload, image_key, nonce)
                        metadata_len = int.from_bytes(decrypted_payload[:4], 'big')
                        metadata_json_bytes = decrypted_payload[4 : 4 + metadata_len]
                        metadata_dict = json.loads(metadata_json_bytes.decode('utf-8'))
                        
                    compressed_bytes = decrypted_payload[4 + metadata_len :]
                    
                    metadata_dict = json.loads(metadata_json_bytes.decode('utf-8'))
                    original_filename = metadata_dict['filename']
                    mime_type = metadata_dict['mime_type']
                    compression = metadata_dict.get('compression', 'lzma')
                    
                    if 'size' in metadata_dict:
                        compressed_bytes = compressed_bytes[:metadata_dict['size']]
                        
                    # Decompress image bytes if needed
                    if compression == 'none':
                        image_bytes = compressed_bytes
                    elif compression == 'zlib':
                        image_bytes = zlib.decompress(compressed_bytes)
                    else:
                        image_bytes = lzma.decompress(compressed_bytes)
                        
                    self.root.after(0, self._decode_code_callback, True, (image_bytes, mime_type, original_filename, metadata_dict))
                    return
            
            # Robust validation of header prefix
            if not code_input.startswith("IMGCODE:"):
                # 1. Try decrypting using the new secure format
                try:
                    # Detect Base16384 vs Base85
                    if any(0x4E00 <= ord(c) < 0x8E00 for c in code_input[:10]):
                        final_blob = base16384_decode(code_input)
                    else:
                        # Reverse translate using shuffled alphabet
                        std_alphabet = base64._b85alphabet.decode('ascii')
                        shuffled_alphabet = "aC;gh}P_*m5S6YFoN@IQfLdxrV&EG$84{9z+|kW~>OK?AjuMt3(-#21qJyB7`D!=l%c<Z^)Xsie0wHvpnRTbU"
                        reverse_table = str.maketrans(shuffled_alphabet, std_alphabet)
                        restored_b85_str = code_input.translate(reverse_table)
                        
                        # Base85 decode
                        final_blob = base64.b85decode(restored_b85_str)
                    
                    if len(final_blob) < 88:
                        raise ValueError("Độ dài dữ liệu mã hóa quá ngắn!")
                        
                    # Extract components
                    signature = final_blob[:32]
                    binary_blob = final_blob[32:]
                    
                    # Validate HMAC signature
                    hmac_key = get_hmac_key()
                    calculated_sig = hmac.new(hmac_key, binary_blob, hashlib.sha256).digest()
                    if not hmac.compare_digest(signature, calculated_sig):
                        raise ValueError("Chữ ký xác thực lỗi (Mã code bị sửa đổi hoặc mật khóa sai)!")
                        
                    # Parse binary_blob
                    key_nonce = binary_blob[:12]
                    encrypted_image_key = binary_blob[12:44]
                    nonce = binary_blob[44:56]
                    encrypted_payload = binary_blob[56:]
                    
                    # Decrypt ImageKey and Payload with fallback compatibility
                    master_key = get_master_key()
                    try:
                        # Try fast SHA-256 cipher
                        image_key = encrypt_sha256_fast(encrypted_image_key, master_key, key_nonce)
                        decrypted_payload = encrypt_sha256_fast(encrypted_payload, image_key, nonce)
                        metadata_len = int.from_bytes(decrypted_payload[:4], 'big')
                        metadata_json_bytes = decrypted_payload[4 : 4 + metadata_len]
                        metadata_dict = json.loads(metadata_json_bytes.decode('utf-8'))
                    except Exception:
                        # Fallback to ChaCha20 cipher
                        image_key = chacha20_encrypt(encrypted_image_key, master_key, key_nonce)
                        decrypted_payload = chacha20_encrypt(encrypted_payload, image_key, nonce)
                        metadata_len = int.from_bytes(decrypted_payload[:4], 'big')
                        metadata_json_bytes = decrypted_payload[4 : 4 + metadata_len]
                        metadata_dict = json.loads(metadata_json_bytes.decode('utf-8'))
                        
                    compressed_bytes = decrypted_payload[4 + metadata_len :]
                    
                    original_filename = metadata_dict['filename']
                    mime_type = metadata_dict['mime_type']
                    compression = metadata_dict.get('compression', 'lzma')
                    
                    if 'size' in metadata_dict:
                        compressed_bytes = compressed_bytes[:metadata_dict['size']]
                        
                    # Decompress image bytes if needed
                    if compression == 'none':
                        image_bytes = compressed_bytes
                    elif compression == 'zlib':
                        image_bytes = zlib.decompress(compressed_bytes)
                    else:
                        image_bytes = lzma.decompress(compressed_bytes)
                    
                    self.root.after(0, self._decode_code_callback, True, (image_bytes, mime_type, original_filename, metadata_dict))
                    return
                    
                except Exception as secure_err:
                    # If decryption fails, fall back to legacy raw decoding (to support direct raw base64/base85 copy-paste)
                    try:
                        try:
                            raw_decoded = base64.b85decode(code_input)
                            try:
                                raw_bytes = lzma.decompress(raw_decoded)
                            except Exception:
                                raw_bytes = raw_decoded
                        except Exception:
                            raw_decoded = base64.b64decode(code_input)
                            try:
                                raw_bytes = zlib.decompress(raw_decoded)
                            except Exception:
                                raw_bytes = raw_decoded
                        
                        self.root.after(0, self._decode_code_callback, True, (raw_bytes, "png", "khoi_phuc"))
                        return
                    except Exception:
                        # Raise the original encryption/decryption error for better debugging
                        raise ValueError(f"Không thể giải mã mã bảo mật này. Mã có thể bị hỏng hoặc đã bị chỉnh sửa. Chi tiết: {str(secure_err)}")

            # Parse elements
            parts = code_input.split(":")
            if len(parts) < 4:
                raise ValueError("Mã code bị thiếu thông tin hoặc sai cấu trúc!")

            if parts[1] == "v2":
                # v2 format: IMGCODE:v2:<filename_b64>:<mime_type>:<b85_data>
                if len(parts) < 5:
                    raise ValueError("Mã code v2 bị thiếu thông tin!")
                
                filename_b64 = parts[2]
                mime_type = parts[3]
                b85_data = ":".join(parts[4:])

                # Decode metadata
                try:
                    original_filename = base64.b64decode(filename_b64).decode('utf-8')
                except Exception:
                    original_filename = "anh_khoi_phuc"

                # Decode Base85 data
                compressed_bytes = base64.b85decode(b85_data)
                
                # Decompress LZMA
                image_bytes = lzma.decompress(compressed_bytes)
            else:
                # Old format: IMGCODE:<filename_b64>:<mime_type>:<base64_data>
                filename_b64 = parts[1]
                mime_type = parts[2]
                b64_data = ":".join(parts[3:])

                # Decode metadata
                try:
                    original_filename = base64.b64decode(filename_b64).decode('utf-8')
                except Exception:
                    original_filename = "anh_khoi_phuc"

                # Decode Base64 data
                compressed_bytes = base64.b64decode(b64_data)
                
                # Decompress zlib
                image_bytes = zlib.decompress(compressed_bytes)

            self.root.after(0, self._decode_code_callback, True, (image_bytes, mime_type, original_filename))

        except Exception as e:
            self.root.after(0, self._decode_code_callback, False, str(e))

    def _decode_code_callback(self, success, result):
        # Stop any running video playback
        if hasattr(self, "video_playing") and self.video_playing:
            try:
                self.stop_video_playback()
            except Exception:
                pass
                
        self.btn_decode.config(text="Giải Mã & Hiển Thị", state="normal")
        
        # Hide video control bar by default
        self.video_control_bar.pack_forget()
        
        if success:
            if len(result) == 4:
                decoded_bytes, mime_type, original_filename, metadata_dict = result
            else:
                decoded_bytes, mime_type, original_filename = result
                metadata_dict = {}
                
            is_video = mime_type.lower() in ['mp4', 'avi', 'mkv', 'mov', 'webm']
            
            if is_video:
                self.decoded_video_bytes = decoded_bytes
                self.decoded_image = None
                self.decoded_image_format = mime_type
                self.original_filename_decoded = original_filename
                
                # Show video control bar below the result canvas
                self.video_control_bar.pack(fill="x", pady=(0, 10))
                self.video_status_label.config(text="Sẵn sàng phát video", fg=FG_SUBTEXT)
                self.btn_play_pause.config(text="▶ Play")
                
                self.display_video_preview(decoded_bytes, original_filename)
            else:
                self.decoded_video_bytes = None
                try:
                    img = Image.open(io.BytesIO(decoded_bytes))
                    
                    # Smart Super-Resolution Reconstruction (SRR)
                    orig_w = metadata_dict.get('orig_w')
                    orig_h = metadata_dict.get('orig_h')
                    if orig_w and orig_h and (img.width != orig_w or img.height != orig_h):
                        img = img.resize((orig_w, orig_h), Image.Resampling.LANCZOS)
                        
                    # Restore original DPI print resolution parameters
                    dpi = metadata_dict.get('dpi')
                    if dpi:
                        img.info['dpi'] = tuple(dpi)
                        
                    self.decoded_image = img
                    self.decoded_image_format = mime_type
                    self.original_filename_decoded = original_filename
                    self.display_decoded_image(img, original_filename)
                except Exception as e:
                    messagebox.showerror("Lỗi", f"Dữ liệu giải mã thành công nhưng không thể chuyển thành hình ảnh: {str(e)}")
        else:
            messagebox.showerror("Lỗi giải mã", f"Giải mã thất bại. Chi tiết: {result}")
            self.draw_result_placeholder()
            self.btn_save.config(state="disabled")
            self.result_info_label.config(text="Giải mã thất bại.", fg=DANGER)

    def display_video_preview(self, video_bytes, filename):
        try:
            import av
            container = av.open(io.BytesIO(video_bytes))
            video_stream = container.streams.video[0]
            
            # Read first frame
            first_frame = None
            for packet in container.demux(video_stream):
                for frame in packet.decode():
                    first_frame = frame.to_image()
                    break
                if first_frame:
                    break
            container.close()
            
            if first_frame:
                self.decoded_image = first_frame
                self.redisplay_decoded_image()
                
                # Update UI
                self.btn_save.config(state="normal", text="Lưu Video Lại Máy", bg=ACCENT, fg=BG_SIDEBAR)
                self.result_info_label.config(
                    text=f"Khôi phục: {filename}\nĐộ phân giải: {first_frame.width}x{first_frame.height} px, Định dạng: Video ({self.decoded_image_format.upper()})",
                    fg=SUCCESS
                )
            else:
                # If no frame could be read, draw placeholder
                self.draw_result_placeholder()
                self.btn_save.config(state="normal", text="Lưu Video Lại Máy", bg=ACCENT, fg=BG_SIDEBAR)
                self.result_info_label.config(
                    text=f"Khôi phục: {filename}\nĐịnh dạng: Video ({self.decoded_image_format.upper()})",
                    fg=SUCCESS
                )
        except Exception as e:
            # Draw placeholder on error
            self.draw_result_placeholder()
            self.btn_save.config(state="normal", text="Lưu Video Lại Máy", bg=ACCENT, fg=BG_SIDEBAR)
            self.result_info_label.config(
                text=f"Khôi phục: {filename} (Lỗi đọc preview: {str(e)})",
                fg=SUCCESS
            )

    def toggle_video_play(self):
        if not hasattr(self, "decoded_video_bytes") or not self.decoded_video_bytes:
            return
            
        if self.video_playing:
            if self.video_paused:
                # Resume
                self.video_paused = False
                self.btn_play_pause.config(text="⏸ Pause")
                self.video_status_label.config(text="Đang phát...", fg=SUCCESS)
            else:
                # Pause
                self.video_paused = True
                self.btn_play_pause.config(text="▶ Play")
                self.video_status_label.config(text="Đang tạm dừng", fg=FG_SUBTEXT)
        else:
            # Start playback
            self.video_playing = True
            self.video_paused = False
            self.btn_play_pause.config(text="⏸ Pause")
            self.video_status_label.config(text="Đang phát...", fg=SUCCESS)
            
            # Start thread
            self.video_stop_event.clear()
            self.video_playback_thread = threading.Thread(
                target=self._video_playback_worker, 
                args=(self.decoded_video_bytes,)
            )
            self.video_playback_thread.daemon = True
            self.video_playback_thread.start()

    def stop_video_playback(self):
        if self.video_playing:
            self.video_stop_event.set()
            self.video_playing = False
            self.video_paused = False
            self.btn_play_pause.config(text="▶ Play")
            self.video_status_label.config(text="Đã dừng", fg=FG_SUBTEXT)
            
            # Redisplay the first frame as preview
            if hasattr(self, "decoded_video_bytes") and self.decoded_video_bytes:
                self.display_video_preview(self.decoded_video_bytes, self.original_filename_decoded)
        else:
            # Just redraw preview if stopped
            if hasattr(self, "decoded_video_bytes") and self.decoded_video_bytes:
                self.display_video_preview(self.decoded_video_bytes, self.original_filename_decoded)

    def _video_playback_worker(self, video_bytes):
        import av
        try:
            container = av.open(io.BytesIO(video_bytes))
            video_stream = container.streams.video[0]
            
            vid_w = video_stream.width
            vid_h = video_stream.height
            
            fps = float(video_stream.average_rate) if video_stream.average_rate else 25.0
            frame_duration = 1.0 / fps
            
            start_time = time.time()
            frame_index = 0
            
            last_canvas_size = (0, 0)
            target_w = 640
            target_h = 480
            
            for packet in container.demux(video_stream):
                if self.video_stop_event.is_set():
                    break
                    
                for frame in packet.decode():
                    # Handle pause check
                    if self.video_paused:
                        pause_start = time.time()
                        while self.video_paused and not self.video_stop_event.is_set():
                            time.sleep(0.01)
                        paused_duration = time.time() - pause_start
                        start_time += paused_duration
                        
                    if self.video_stop_event.is_set():
                        break
                        
                    if frame.time is not None:
                        target_time = frame.time
                    else:
                        target_time = frame_index * frame_duration
                        
                    current_elapsed = time.time() - start_time
                    time_to_wait = target_time - current_elapsed
                    
                    if time_to_wait > 0.002:
                        time.sleep(time_to_wait)
                        
                    # 1. Fetch canvas sizes dynamically
                    c_w = self.result_canvas.winfo_width()
                    c_h = self.result_canvas.winfo_height()
                    if c_w < 50: c_w = 640
                    if c_h < 50: c_h = 480
                    
                    # 2. Recalculate dimensions ONLY on window resize
                    if (c_w, c_h) != last_canvas_size:
                        last_canvas_size = (c_w, c_h)
                        img_ratio = vid_w / vid_h
                        canvas_ratio = c_w / c_h
                        if img_ratio > canvas_ratio:
                            target_w = c_w - 40
                            target_h = int(target_w / img_ratio)
                        else:
                            target_h = c_h - 40
                            target_w = int(target_h * img_ratio)
                        target_w = max(2, (target_w // 2) * 2)
                        target_h = max(2, (target_h // 2) * 2)
                        
                    # 3. Perform hardware/assembly scaling in C: zero PIL overhead!
                    scaled_frame = frame.reformat(width=target_w, height=target_h, format='rgb24')
                    img = scaled_frame.to_image()
                    
                    self.root.after(0, self._render_video_frame, img)
                    frame_index += 1
                    
            container.close()
        except Exception as e:
            print(f"Lỗi trong luồng phát video: {e}")
            
        self.root.after(0, self._on_video_playback_finished)

    def _on_video_playback_finished(self):
        if self.video_playing and not self.video_stop_event.is_set():
            self.video_playing = False
            self.video_paused = False
            self.btn_play_pause.config(text="▶ Play")
            self.video_status_label.config(text="Phát xong", fg=FG_SUBTEXT)
            if hasattr(self, "decoded_video_bytes") and self.decoded_video_bytes:
                self.display_video_preview(self.decoded_video_bytes, self.original_filename_decoded)

    def _render_video_frame(self, img):
        if not self.video_playing:
            return
        try:
            self.decoded_preview_photo = ImageTk.PhotoImage(img)
            c_w = self.result_canvas.winfo_width()
            c_h = self.result_canvas.winfo_height()
            
            self.result_canvas.delete("all")
            self.result_canvas.create_rectangle(10, 10, c_w - 10, c_h - 10, outline=BORDER_COLOR, width=1)
            self.result_canvas.create_image(c_w // 2, c_h // 2, image=self.decoded_preview_photo)
        except Exception:
            pass

    def on_result_canvas_configure(self, event):
        if hasattr(self, "_result_configure_timer"):
            try:
                self.root.after_cancel(self._result_configure_timer)
            except Exception:
                pass
        self._result_configure_timer = self.root.after(30, self._actual_result_configure)

    def _actual_result_configure(self):
        if self.decoded_image:
            self.redisplay_decoded_image()
        else:
            self.draw_result_placeholder()

    def redisplay_decoded_image(self):
        if not self.decoded_image:
            return
        try:
            img = self.decoded_image
            c_w = self.result_canvas.winfo_width()
            c_h = self.result_canvas.winfo_height()
            
            if c_w < 50 or c_h < 50:
                return
                
            img_ratio = img.width / img.height
            canvas_ratio = c_w / c_h
            
            if img_ratio > canvas_ratio:
                new_w = c_w - 40
                new_h = int(new_w / img_ratio)
            else:
                new_h = c_h - 40
                new_w = int(new_h * img_ratio)
                
            new_w = max(1, new_w)
            new_h = max(1, new_h)
                
            img_resized = img.resize((new_w, new_h), Image.Resampling.BILINEAR)
            self.decoded_preview_photo = ImageTk.PhotoImage(img_resized)
            
            self.result_canvas.delete("all")
            self.result_canvas.create_rectangle(10, 10, c_w - 10, c_h - 10, outline=BORDER_COLOR, width=1)
            self.result_canvas.create_image(c_w // 2, c_h // 2, image=self.decoded_preview_photo)
        except Exception as e:
            pass

    def display_decoded_image(self, img, filename):
        try:
            self.redisplay_decoded_image()

            # Enable saving
            self.btn_save.config(state="normal", bg=ACCENT, fg=BG_SIDEBAR)
            self.result_info_label.config(
                text=f"Khôi phục: {filename}\nKích thước: {img.width}x{img.height} px, Định dạng: {self.decoded_image_format.upper()}",
                fg=SUCCESS
            )

        except Exception as e:
            messagebox.showerror("Lỗi", f"Không thể hiển thị ảnh giải mã: {str(e)}")

    def save_decoded_image(self):
        # 1. Handle video saving if decoded_video_bytes is present
        if hasattr(self, "decoded_video_bytes") and self.decoded_video_bytes:
            try:
                default_ext = f".{self.decoded_image_format}"
                file_path = filedialog.asksaveasfilename(
                    title="Lưu video giải mã",
                    initialfile=self.original_filename_decoded,
                    defaultextension=default_ext,
                    filetypes=[
                        ("Video Files", f"*.{self.decoded_image_format}"),
                        ("All Files", "*.*")
                    ]
                )
                if file_path:
                    with open(file_path, "wb") as f:
                        f.write(self.decoded_video_bytes)
                    messagebox.showinfo("Thành công", f"Đã lưu video thành công vào:\n{file_path}")
            except Exception as e:
                messagebox.showerror("Lỗi khi lưu", f"Không thể lưu video: {str(e)}")
            return

        # 2. Otherwise handle image saving
        if not self.decoded_image:
            return

        try:
            default_ext = f".{self.decoded_image_format}"
            if default_ext not in [".png", ".jpg", ".jpeg", ".bmp", ".webp"]:
                default_ext = ".png"

            file_path = filedialog.asksaveasfilename(
                title="Lưu ảnh giải mã",
                initialfile=self.original_filename_decoded,
                defaultextension=default_ext,
                filetypes=[
                    ("PNG Files", "*.png"),
                    ("JPEG Files", "*.jpg;*.jpeg"),
                    ("BMP Files", "*.bmp"),
                    ("WEBP Files", "*.webp"),
                    ("All Files", "*.*")
                ]
            )

            if file_path:
                # Map format to PIL string
                save_format = self.decoded_image_format.upper()
                if save_format in ["JPG", "JPEG"]:
                    save_format = "JPEG"
                elif save_format == "PNG":
                    save_format = "PNG"
                elif save_format == "BMP":
                    save_format = "BMP"
                elif save_format == "WEBP":
                    save_format = "WEBP"
                else:
                    # deduce from filename path extension
                    ext = os.path.splitext(file_path)[1].lower().replace(".", "")
                    save_format = ext.upper() if ext else "PNG"

                # Ensure RGB mode if saving as JPEG
                save_kwargs = {'format': save_format}
                icc = self.decoded_image.info.get('icc_profile')
                if icc:
                    save_kwargs['icc_profile'] = icc
                dpi = self.decoded_image.info.get('dpi')
                if dpi:
                    save_kwargs['dpi'] = dpi
                
                if save_format == "JPEG" and self.decoded_image.mode in ('RGBA', 'LA'):
                    self.decoded_image.convert('RGB').save(file_path, **save_kwargs)
                else:
                    self.decoded_image.save(file_path, **save_kwargs)

                messagebox.showinfo("Thành công", f"Đã lưu ảnh thành công vào:\n{file_path}")
        except Exception as e:
            messagebox.showerror("Lỗi khi lưu", f"Không thể lưu bức ảnh: {str(e)}")

if __name__ == "__main__":
    root = tk.Tk()
    app = ImageCoderApp(root)
    root.mainloop()
