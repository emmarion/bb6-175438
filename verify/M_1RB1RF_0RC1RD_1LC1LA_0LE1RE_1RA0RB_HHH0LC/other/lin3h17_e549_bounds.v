From L3 Require lin3e259_index lin3e27_geo lin3e38_fin lin3e38_k2 lin3e504_band lin3e530_ledger lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h17_e546_band lin3h17_e546_cut lin3h17_e546_gate.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index lin3e38_fin lin3e504_band.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lin3e504_hist.due lin3e257_exit.exitR.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h17_e546_band lin3h17_e546_gate lin3h17_e546_cut.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma starting_at ka Q : 6<=ka ->
 inputAt lam2 (kap2K ka) (due ka 0) Q=due ka Q.
Proof.
 intro K. induction Q as [|Q IH];[reflexivity|].
 change (lam2*inputAt lam2 (kap2K ka) (due ka 0) Q+kap2K ka=due ka (S Q))%Z.
 rewrite IH. symmetry. exact (due_step ka Q K).
Qed.
Lemma dated_bounds ka Q R m :
 6<=ka -> Q<=R -> rootLimit ka R -> m=markerAt 2 Q ->
 (0<=passAt lam2 (kap2K ka) (due ka 0) Q m<=M2K ka)%Z.
Proof.
 intros K H L ->. pose proof (proj1 (limit_iff _ _ K) (prior_limit ka Q R K H L)) as B.
 unfold passAt. rewrite starting_at by exact K.
 change (0<=exitPay ka Q (markerAt 2 Q)<=M2K ka)%Z.
 rewrite <-mark_out by exact K.
 assert (J:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 pose proof (current_band ka Q _ _ K J B (le_n _)) as Y.
 split;[|exact (band_max _ _ Y)].
 pose proof (proj1 Y) as T. unfold lo2K in T. unfold mark. lia.
Qed.
End Line.
