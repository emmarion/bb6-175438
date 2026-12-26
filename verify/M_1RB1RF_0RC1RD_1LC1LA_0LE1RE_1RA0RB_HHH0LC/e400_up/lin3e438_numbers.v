From L3 Require lin3e438_compare_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e321_band lin3e321_compare lin3e437_inst.
Local Open Scope Z_scope.
Lemma marker92 : num 92*weight6<=deno 92 6900*unit_size 6.
Proof. apply lin3e438_compare_run.up6. apply Z.leb_le. (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Lemma marker93 : deno 93 15000*unit_size 6<=num 93*weight6.
Proof. apply lin3e438_compare_run.down6. apply Z.leb_le. (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
