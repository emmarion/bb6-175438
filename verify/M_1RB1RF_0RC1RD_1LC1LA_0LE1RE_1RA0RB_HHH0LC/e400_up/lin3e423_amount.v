From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e257_forget lin3e257_jump lin3e258_forecast lin3e391_top lin3e230_cost lin3e230_tight lin3e391_range lin3e214_end lin3e257_div lin3e297_saved lin3e297_interval lin3e288_reserve lin3e412_range lin3e273_local lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition offer_band h u := 3*p4 h<=u<=17*p4 h.
Lemma charge_window d r v :
 let P:=dP d in RegA P -> phaseR v=3%nat -> payable d r v ->
 gap_at P v-8*p4 (S (Pnx P))<=forecast d r v<=gap_at P v.
Proof.
 intros P R F Pay.
 destruct v as [[[j G] [g|]] [gf|]];try discriminate.
 destruct Pay as (_ & (A & B & _) & _).
 pose proof (bill_interval P (outR d r j) g R A B) as [L U].
 change (thirdGap P gf-8*p4 (S (Pnx P))<=
    thirdGap P gf-bill P (outR d r j) g/15<=thirdGap P gf). lia.
Qed.
Lemma marked_interval d m i v :
 let P:=dP d in let out:=snd (jumpR d m (cleared i v) 3) in
 LvD d -> RegA P -> top_budget d m (cleared i v) 4 ->
 Z.of_nat v-2-4096*p4 (P+P)<=gap_at P out<=Z.of_nat v+p4 P.
Proof.
 intros P out L R T.
 destruct (marked_pair d m i v 4 L ltac:(lia) T) as (A & B & C & F).
 pose proof (saved_bounds P (N.of_nat (v-2)) _ _ R A C F) as W.
 unfold P,out. rewrite marked_gap. fold P.
 unfold save,hold in W. unfold frozen. cbv zeta in W |- *.
 fold P in B. rewrite (p4_eq P). lia.
Qed.
Lemma marked_offer d m i v x out h :
 let P:=dP d in
 LvD d -> RegA P -> (Pnx P+4<=h)%nat ->
 p4 (S h)<=Z.of_nat v-2 -> Z.of_nat v<=16*p4 h ->
 top_budget d m (cleared i v) 4 ->
 out=snd (jumpR d m (cleared i v) 3) -> phaseR out=3%nat ->
 payable d x out -> offer_band h (forecast d x out).
Proof.
 intros P L R Room Min Max T Eq F Pay.
 pose proof (marked_interval d m i v L R T) as G. cbv zeta in G. rewrite <-Eq in G.
 pose proof (charge_window d x out R F Pay) as H.
 fold P in G,H.
 pose proof (compare_p4 (P+P+7) h ltac:(unfold Pnx in Room;lia)) as A.
 pose proof (compare_p4 (S (Pnx P)+3) h ltac:(lia)) as B.
 rewrite p4plus in A,B. change (p4 7) with 16384 in A. change (p4 3) with 64 in B.
 pose proof (compare_p4 P h ltac:(unfold Pnx in Room;lia)). pose proof (four_pos h).
 rewrite fourS in Min. unfold offer_band. lia.
Qed.
