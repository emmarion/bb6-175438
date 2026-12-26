From L3 Require lin3e223_place lin3e255_tick lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e38_fin lin3e38_k2 lin3e39_link lin3e42_fast lin3e504_band lin3e504_hist lin3e504_update lin3e505_pay lin3e530_ledger lin3e534_land lin3e546_band lin3e546_cut lin3e546_gate lin3e549_error lin3e549_fee lin3e549_four lin3e549_weight.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e288_reserve lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_fee lin3e549_weight lin3e549_error lin3e255_tick lin3e257_measured lin3e259_index lin3e504_hist lin3e504_update lin3e505_pay lin3e534_land lin3e546_band lin3e546_gate lin3e546_cut lin3e38_fin lin3e223_place lin3e504_band lin3e549_four.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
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
Definition core0 ka u := passAt lam2 (kap2K ka) (due ka 0) (4*u+3) (2*u+1).
Theorem priced_cycle ka u R :
 6<=ka -> 4*S u+3<=R -> rootLimit ka R ->
 payable4 (lowD ka 3) (core0 ka u).
Proof.
 intros K H L.
 destruct (markers_four (S u)) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K ka) (core0 ka u) /\
    0<=rbG lam2 (kap2K ka) (core0 ka u)<=M2K ka /\
    0<=rcG lam2 (kap2K ka) (core0 ka u) /\ 0<=rdG lam2 (kap2K ka) (core0 ka u))%Z.
 unfold core0. rewrite <-A,<-B,<-C,<-D.
 replace (S (4*u+3)) with (4*S u) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S u) R (S (2*u+1)) K ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S u)) with (4*S u+1) by lia.
 split;[exact (dated_bounds ka (4*S u+1) R (S (S (2*u+1))) K ltac:(lia) L ltac:(lia))|].
 replace (S (4*S u+1)) with (4*S u+2) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S u+2) R (S (S (2*u+1))) K ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S u+2)) with (4*S u+3) by lia.
 exact (proj1 (dated_bounds ka (4*S u+3) R (S (S (S (2*u+1)))) K ltac:(lia) L ltac:(lia))).
Qed.
Lemma core0_next ka u :
 core0 ka (S u)=nextCore (lowD ka 3) (core0 ka u).
Proof.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (_ & _ & _ & _ & F).
 unfold core0. replace (4*S u+3) with (S (S (S (S (4*u+3))))) by lia.
 replace (2*S u+1) with (S (S (2*u+1))) by lia. exact F.
Qed.
Definition callDate u := 4*S (S u)+3.
Theorem root_ready_cycle ka u G :
 6<=ka -> rootLimit ka (callDate u) -> rich (upperP ka) G ->
 cycleReady (lowD ka 3) (core0 ka u) G.
Proof.
 intros K L T. split;[apply root_ok;lia|].
 split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (callDate u) K);[unfold callDate;lia|exact L]|].
 rewrite <-core0_next. exact (conj (priced_cycle ka (S u) _ K (le_n _) L) T).
Qed.
