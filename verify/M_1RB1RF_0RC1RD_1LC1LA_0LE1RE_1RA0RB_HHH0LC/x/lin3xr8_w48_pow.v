(* lin3xr8_w48_pow: lin3w48_pow WITH THE BASE WIDTH A PARAMETER (class lin3xr8_width.Width). Written by work/lin3xr8/gen.py: only the items that depend on the width, text unchanged; the rest is imported from lin3w48_pow. *)
From L3 Require lin3w08_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst.
From L3 Require lin3xr8_width.
From L3 Require Import lin3w48_pow.
Section WidthS.
Context {wdt:lin3xr8_width.Width}.
Local Open Scope Z_scope.
Definition baseW : Z := lin3xr8_width.wB.
Definition upN (f:fl) : fl := upW baseW f.
Definition dnN (f:fl) : fl := dnW baseW f.
Definition mulU (f g:fl) : fl := mulUW baseW f g.
Definition mulD (f g:fl) : fl := mulDW baseW f g.
Definition nextD (f:fl) : fl := let h:=mulD f (muD f) in mulD h h.
Lemma upN_ok x f : UB x f -> UB x (upN f). Proof. apply upW_ok. Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f). Proof. apply dnW_ok. Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g). Proof. apply mulUW_ok. Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g). Proof. apply mulDW_ok. Qed.
Lemma nextD_ok x f : 1<=x -> LB x f -> LB (lamNext x) (nextD f).
Proof.
 intros X H. unfold lamNext,nextD. cbv zeta. rewrite Z.pow_2_r.
 apply mulD_ok;(apply mulD_ok;[exact H|apply muD_ok;assumption]).
Qed.
Lemma UB_const c : 0<=c -> UB c (upN (c,0)).
Proof. intro C. apply upN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Lemma LB_const c : 0<=c -> LB c (dnN (c,0)).
Proof. intro C. apply dnN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Fixpoint lamD (i:nat) : fl := match i with O => dnN (lam2,0) | S j => nextD (lamD j) end.
Theorem lamD_ok i : LB (lamT i) (lamD i).
Proof.
 induction i as [|i IH];[cbn [lamT lamD];apply LB_const;unfold lam2;lia|].
 cbn [lamT lamD]. apply nextD_ok;[apply lamT_low|exact IH].
Qed.
End WidthS.
