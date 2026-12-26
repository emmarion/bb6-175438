From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e92_inv lin3e227_relay lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e498_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e504_band lin3h15_base lin3h15_e504_hist.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Lemma due_band ka Q :
 (6<=ka)%nat -> (40+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 pose proof origin_range as OR_.
 intros K H. unfold due,remB,balanceAt. apply early_band;[exact K| |].
 - destruct (dated_indices Q) as (E & F). unfold expOK. lia.
 - rewrite (proj1 (dated_indices Q)). lia.
Qed.
Local Opaque balanceAt.
Lemma aged_band ka Q j :
 (6<=ka)%nat -> (40+8*((j+j)+Q)<=12*ka)%nat ->
 highBand ka (aged ka j (due ka Q)).
Proof.
 intros K H. destruct (due_band ka Q K ltac:(lia)) as (L & [D _] & V).
 destruct (due_band ka (j+j+Q) K H) as (_ & [_ U] & _).
 assert (A:vL lam2 (kap2K ka) (due ka Q)<=vL lam2 (kap2K ka) (aged ka j (due ka Q))<=
   vL lam2 (kap2K ka) (due ka (j+j+Q))).
 { rewrite aged_mass,due_mass by exact K. destruct (two_rates j) as (P & R).
   split;[rewrite <-Z.mul_1_l at 1|];apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold highBand. unfold vL,lam2 in *. lia.
Qed.
Theorem written_band ka Q j :
 (6<=ka)%nat -> (40+16*Q<=12*ka)%nat -> (j<Q)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka Q) j).
Proof.
 intros K H J. rewrite written_value by assumption. unfold old. apply aged_band;lia.
Qed.
End Line.
