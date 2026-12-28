import Book52

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit52_256 : test52 256 = true := by decide +kernel
private theorem hit52_257 : test52 257 = true := by decide +kernel
private theorem hit52_258 : test52 258 = true := by decide +kernel
private theorem hit52_259 : test52 259 = true := by decide +kernel
private theorem hit52_260 : test52 260 = true := by decide +kernel
private theorem hit52_261 : test52 261 = true := by decide +kernel
private theorem hit52_262 : test52 262 = true := by decide +kernel
private theorem hit52_263 : test52 263 = true := by decide +kernel
private theorem hit52_264 : test52 264 = true := by decide +kernel
private theorem hit52_265 : test52 265 = true := by decide +kernel
private theorem hit52_266 : test52 266 = true := by decide +kernel
private theorem hit52_267 : test52 267 = true := by decide +kernel
private theorem hit52_268 : test52 268 = true := by decide +kernel
private theorem hit52_269 : test52 269 = true := by decide +kernel
private theorem hit52_270 : test52 270 = true := by decide +kernel
private theorem hit52_271 : test52 271 = true := by decide +kernel
private theorem hit52_272 : test52 272 = true := by decide +kernel
private theorem hit52_273 : test52 273 = true := by decide +kernel
private theorem hit52_274 : test52 274 = true := by decide +kernel
private theorem hit52_275 : test52 275 = true := by decide +kernel
private theorem hit52_276 : test52 276 = true := by decide +kernel
private theorem hit52_277 : test52 277 = true := by decide +kernel
private theorem hit52_278 : test52 278 = true := by decide +kernel
private theorem hit52_279 : test52 279 = true := by decide +kernel
private theorem hit52_280 : test52 280 = true := by decide +kernel
private theorem hit52_281 : test52 281 = true := by decide +kernel
private theorem hit52_282 : test52 282 = true := by decide +kernel
private theorem hit52_283 : test52 283 = true := by decide +kernel
private theorem hit52_284 : test52 284 = true := by decide +kernel
private theorem hit52_285 : test52 285 = true := by decide +kernel
private theorem hit52_286 : test52 286 = true := by decide +kernel
private theorem hit52_287 : test52 287 = true := by decide +kernel
theorem batch52_8 : span test52 256 32 :=
  (add_spans test52 256 16 16
 (add_spans test52 256 8 8
 (add_spans test52 256 4 4
 (add_spans test52 256 2 2
 (add_spans test52 256 1 1
 (start_point test52 256 hit52_256)
 (start_point test52 257 hit52_257))
 (add_spans test52 258 1 1
 (start_point test52 258 hit52_258)
 (start_point test52 259 hit52_259)))
 (add_spans test52 260 2 2
 (add_spans test52 260 1 1
 (start_point test52 260 hit52_260)
 (start_point test52 261 hit52_261))
 (add_spans test52 262 1 1
 (start_point test52 262 hit52_262)
 (start_point test52 263 hit52_263))))
 (add_spans test52 264 4 4
 (add_spans test52 264 2 2
 (add_spans test52 264 1 1
 (start_point test52 264 hit52_264)
 (start_point test52 265 hit52_265))
 (add_spans test52 266 1 1
 (start_point test52 266 hit52_266)
 (start_point test52 267 hit52_267)))
 (add_spans test52 268 2 2
 (add_spans test52 268 1 1
 (start_point test52 268 hit52_268)
 (start_point test52 269 hit52_269))
 (add_spans test52 270 1 1
 (start_point test52 270 hit52_270)
 (start_point test52 271 hit52_271)))))
 (add_spans test52 272 8 8
 (add_spans test52 272 4 4
 (add_spans test52 272 2 2
 (add_spans test52 272 1 1
 (start_point test52 272 hit52_272)
 (start_point test52 273 hit52_273))
 (add_spans test52 274 1 1
 (start_point test52 274 hit52_274)
 (start_point test52 275 hit52_275)))
 (add_spans test52 276 2 2
 (add_spans test52 276 1 1
 (start_point test52 276 hit52_276)
 (start_point test52 277 hit52_277))
 (add_spans test52 278 1 1
 (start_point test52 278 hit52_278)
 (start_point test52 279 hit52_279))))
 (add_spans test52 280 4 4
 (add_spans test52 280 2 2
 (add_spans test52 280 1 1
 (start_point test52 280 hit52_280)
 (start_point test52 281 hit52_281))
 (add_spans test52 282 1 1
 (start_point test52 282 hit52_282)
 (start_point test52 283 hit52_283)))
 (add_spans test52 284 2 2
 (add_spans test52 284 1 1
 (start_point test52 284 hit52_284)
 (start_point test52 285 hit52_285))
 (add_spans test52 286 1 1
 (start_point test52 286 hit52_286)
 (start_point test52 287 hit52_287))))))
#print axioms batch52_8
end SparsePowers.Certificate.Sieve
