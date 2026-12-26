(* lin3ya0_z_xg8_pow: lin3xg8_pow, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3w08_pow lin3w48_pow lin3ya0_z_w48_pow lin3xg8_kern.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3xg8_kern.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg8_pow.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Definition mulUq (f g:fl) : fl := upN (mulQ (fst f) (fst g),snd f+snd g).
Definition mulDq (f g:fl) : fl := dnN (mulQ (fst f) (fst g),snd f+snd g).
Lemma mulUq_ok f g : mulUq f g=mulU f g. Proof. unfold mulUq. rewrite mulQ_ok. reflexivity. Qed.
Lemma mulDq_ok f g : mulDq f g=mulD f g. Proof. unfold mulDq. rewrite mulQ_ok. reflexivity. Qed.
Definition nextDq (f:fl) : fl := let h:=mulDq f (lin3w08_pow.muD f) in dnN (sqZ 3 (fst h),snd h+snd h).
Lemma nextDq_ok f : nextDq f=nextD f. Proof. unfold nextDq,nextD. cbv zeta. rewrite sqZ_ok,mulDq_ok. reflexivity. Qed.
Definition stepUq (f:fl) : fl := let h:=mulUq f (mxU f) in upN (sqZ 3 (fst h),snd h+snd h).
Lemma stepUq_ok f : stepUq f=(let h:=mulU f (mxU f) in mulU h h). Proof. unfold stepUq. cbv zeta. rewrite sqZ_ok,mulUq_ok. reflexivity. Qed.
End WidthS.
