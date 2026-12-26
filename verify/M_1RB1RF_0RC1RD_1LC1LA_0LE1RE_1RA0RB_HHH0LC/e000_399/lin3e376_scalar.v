From L3 Require lin3e223_cycle lin3e227_relay lin3e228_free lin3e228_loop lin3e228_two lin3e236_back lin3e236_fresh lin3e236_turns lin3e237_amount lin3e238_cross lin3e239_band lin3e239_edge lin3e255_tick lin3e257_budget lin3e257_measured lin3e258_forecast lin3e259_origin lin3e375_forecast lin3e375_size.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e236_turns lin3e228_two lin3e236_back lin3e236_fresh lin3e257_budget lin3e257_measured lin3e258_forecast lin3e375_size lin3e375_forecast lin3e237_amount lin3e238_cross lin3e239_band lin3e239_edge.
Import ListNotations.
From L3 Require Import lin3e259_origin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition incoming3 ka r m := budget3 ka (originLast (lowD ka 3) 0 m r).
Definition placedGap ka r m y :=
 Z.to_nat (forecast (lowD ka 3) r (m,N.of_nat (y-2),None,None) - toll3 ka).
Definition contactMap ka r m y :=
 let u:=incoming3 ka r m in let h:=placedGap ka r m y in
 (even4 ka,debt4 ka u h,mass4 ka u h).
Local Opaque forecast lin3e257_gate.scaleR balanceAt lin3e237_affine.next3 budget3.
Lemma pass_payment ka i t st :
 3<=ka -> gates ka i t -> Aligned ka i t st -> hasSpace st ->
 let d:=lowD ka 3 in
 forecast d (balanceAt ka i t) (brief st)=
 forecast d (balanceAt ka (nextEight i) (twoExtra t)) (brief (lin3e228_free.advance ka i t st)).
Proof.
 intros K G (Inv & F) Space d.
 rewrite (forecast_skip d _ _ (root_ok _ _ _ _ K) Inv F Space). unfold d. rewrite slot_low.
 rewrite (lin3e228_free.next_value _ _ _ K G). reflexivity.
Qed.
Lemma carry_prices ka i t rs y a h :
 let u:=balanceAt ka i t in let m:=length rs in
 3<=ka -> rs<>[] -> window ka i t 16 -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 incoming3 ka u m=budget3 ka (last rs 0%Z) /\ placedGap ka u m y=h.
Proof.
 intros u m K R W ((A & _) & (B & _) & (C & _) & (D & _)) Paid.
 pose proof (window_checks _ _ _ _ K W) as G.
 pose proof (proj1 (G 0 ltac:(lia))) as G0. rewrite !Nat.add_0_r in G0.
 assert (G1:gates ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia. exact (proj1 (G 1 ltac:(lia))). }
 assert (G2:gates ka (twice nextEight i) (twice twoExtra t)).
 { unfold twice,nextEight,twoExtra. replace (i+8+8) with (i+8*2) by lia.
   replace (S (S (S (S t)))) with (t+2*2) by lia. exact (proj1 (G 2 ltac:(lia))). }
 split.
 - unfold incoming3,m. f_equal.
   exact (base_last _ _ (N.of_nat (y-2)) _ (root_ok _ _ _ _ K) R (proj1 A) (proj2 A)).
 - pose proof (fresh_step ka u rs y) as (S0a & Train & _).
   pose proof (after_two ka (nextEight i) (twoExtra t) _ Train) as (S1a & S2a & _).
   pose proof (pass_payment _ _ _ _ K G0 A S0a) as P0.
   pose proof (pass_payment _ _ _ _ K G1 B S1a) as P1.
   pose proof (pass_payment _ _ _ _ K G2 C S2a) as P2.
   pose proof (issued_forecast _ _ _ _ _ _ 3 K D Paid) as P3.
   pose proof (eq_trans P0 (eq_trans P1 (eq_trans P2 P3))) as E.
   change (Z.to_nat (forecast (lowD ka 3) (balanceAt ka i t) (brief (freshL rs y))-toll3 ka)=h).
   rewrite E. replace (Z.of_nat h+toll3 ka-toll3 ka)%Z with (Z.of_nat h) by lia. apply Nat2Z.id.
Qed.
