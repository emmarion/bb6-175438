From L3 Require lin3w48_c_x12_line lin3w48_c_x21_safe.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests.
Local Open Scope Z_scope.
Definition leZ (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(Z.min 2400 (snd g-snd f)) else if snd f-snd g<=?2400 then fst f*2^(snd f-snd g)<=?fst g else false.
Lemma leZ_eq f g : leZ f g=leS f g.
Proof. unfold leZ,leS. destruct (snd f<=?snd g);[reflexivity|]. destruct (snd f-snd g<=?2400);reflexivity. Qed.
Theorem leZ_bounds x y f g : UB x f -> LB y g -> leZ f g=true -> x<=y.
Proof. rewrite leZ_eq. apply leS_bounds. Qed.
Definition tightLZ (k j:nat) (U I X:Z) : bool := if 0<=?X then leZ (mulU (5,0) (mulU (gU j U I) (kU k j))) (mulD (16336,0) (topD j X)) else false.
Definition cornLZ (k j:nat) (U I X:Z) : bool :=
 if 0<=?X then leZ (mulU (1,39) (mulU (powU (lxU (S j)) 7) (mulU (gU (S j) U I) (mulU (mulU (mxU (lxU (S j))) (powU (lxU (S j)) 3)) (kU k j)))))
  (mulD (16336,0) (mulD (1,36+16*Z.of_nat j) (1,X))) else false.
Definition highLZ (k j:nat) (U I X:Z) : bool := if 0<=?X then leZ (mulU (16336,4) (topU j X)) (mulD (gD j U I) (kL k j)) else false.
Definition zeroLZ (k j:nat) (U X:Z) : bool := if 0<=?X then leZ (mulU (1,12) (mulU (zpU (lxU (S j)) U) (kU k j))) (mulD (4095*16336,3) (topD j X)) else false.
Lemma tight_eq k j U I X : tightLZ k j U I X=lin3w48_c_x21_safe.tightLT k j U I X. Proof. unfold tightLZ. rewrite leZ_eq. reflexivity. Qed.
Lemma corn_eq k j U I X : cornLZ k j U I X=lin3w48_c_x12_line.cornLT k j U I X. Proof. unfold cornLZ. rewrite leZ_eq. reflexivity. Qed.
Lemma high_eq k j U I X : highLZ k j U I X=lin3w48_c_x12_line.highLT k j U I X. Proof. unfold highLZ. rewrite leZ_eq. reflexivity. Qed.
Lemma zero_eq k j U X : zeroLZ k j U X=lin3w48_c_x12_line.zeroLT k j U X. Proof. unfold zeroLZ. rewrite leZ_eq. reflexivity. Qed.
