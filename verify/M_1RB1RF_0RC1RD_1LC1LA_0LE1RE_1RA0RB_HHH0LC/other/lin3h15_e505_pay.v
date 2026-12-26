From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_land lin3e505_cross lin3e504_band lin3e223_place lin3e38_fin lin3e38_k2 lin3e257_exit lin3e257_gate lin3e257_measured lin3e259_trail.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e504_band.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Definition exitPay ka Q m := outR (lowD ka 3) (due ka Q) m.
Theorem mark_out ka Q j : (6<=ka)%nat ->
 mark ka (S Q) j=exitPay ka Q j.
Proof.
 intro K. unfold mark,trailAt,exitPay. f_equal.
 change ((due ka (S Q)-kap2K ka)/lam2=due ka Q).
 apply exact_quotient;[unfold lam2;lia|]. rewrite due_step by exact K. lia.
Qed.
Lemma last_out ka Q m : (6<=ka)%nat -> (m<=Q)%nat ->
 last (newL (upperP ka) (due ka Q) (writes ka Q m)) 0=exitPay ka Q m.
Proof.
 intros K M. rewrite rewrite_row by assumption.
 unfold writes. rewrite seq_S,map_app. cbn [map]. rewrite last_last. exact (mark_out ka Q m K).
Qed.
Definition canLand ka Q m :=
 forall j, (j<=m)%nat -> full_land (upperP ka) (Z.to_N (exitPay ka Q j)).
Theorem safe_row ka Q m :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat -> canLand ka Q m ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m).
Proof.
 intros K H M A. split.
 - unfold writes. rewrite Forall_map,Forall_forall. intros j J. apply in_seq in J.
   pose proof (written_band ka Q j K ltac:(lia) ltac:(lia)) as B.
   exact (conj (proj1 B) (band_max _ _ B)).
 - rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
   intros j J. apply in_seq in J.
   pose proof (written_band ka (S Q) j K H ltac:(lia)) as B.
   split;[exact (conj (proj1 B) (band_max _ _ B))|].
   specialize (A j ltac:(lia)). rewrite <-(mark_out ka Q j K) in A. exact A.
Qed.
End Line.
