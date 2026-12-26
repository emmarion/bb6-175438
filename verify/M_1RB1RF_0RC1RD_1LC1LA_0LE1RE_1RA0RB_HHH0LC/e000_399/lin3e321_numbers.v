From L3 Require lin3e321_compare_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e320_five lin3e321_band lin3e321_compare.
Local Open Scope Z_scope.
Lemma marker11 : num 11*mid_value<=deno 11 249*unit_size 5.
Proof. apply lin3e321_compare_run.up. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma marker12 : deno 12 900*unit_size 5<=num 12*mid_value.
Proof. apply lin3e321_compare_run.down. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma marker13 : num 13*mid_value<=deno 13 4000*unit_size 5.
Proof. apply lin3e321_compare_run.up. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma marker14 : deno 14 15000*unit_size 5<=num 14*mid_value.
Proof. apply lin3e321_compare_run.down. apply Z.leb_le. vm_compute. reflexivity. Qed.
