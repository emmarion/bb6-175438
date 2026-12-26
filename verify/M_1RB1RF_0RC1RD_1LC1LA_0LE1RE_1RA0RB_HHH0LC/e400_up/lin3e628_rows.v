From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e293_unwind lin3c9_glue lin3e257_budget lin3e258_forecast lin3e277_rows lin3e279_rows lin3e280_gap lin3e292_choose lin3e292_return lin3e293_walk lin3e625_rows lin3e216_room lin3e230_cost lin3e257_gate lin3e292_price lin3e41_tow lin3e52_even lin3e624_vsend lin3e625_walk lin3e628_space lin3e628_plain lin3e628_violet.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_direct_unwind ds ss r s n l Rt p c :
 let answer:=receipt ds ss r p in let a:=snd answer in
 wide_separation (child_size ds) p -> WOv (S (S p)) *> 0inf=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists R R0 Bs b, rebuilt_tail ds p answer R /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l answer a A E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & Stop). rewrite <-E in Stop.
   destruct (wide_send_direct _ _ _ _ _ _ p _ _ A M Stop) as (K & V & Run).
   set (o:=fst answer).
   destruct (as_walk o (sizeAt o (child_size [d]) p) l Bs a K) as (R & R0 & Us & b & F & Ge & L & Eq & Gap).
   change (c -[tm]->+ backState o (sizeAt o (child_size [d]) p) (ls l (btoks Bs)) (N.to_nat a)) in Run.
   rewrite Eq in Run.
   exists R,R0,(Us++Bs),b. split;[exact (conj F (conj K V))|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split;[exact Run|].
   rewrite lin3e9_ret.gapsR_app,Gap. exact (restore_row _ _ _ _ _ _ a R X).
 - destruct (IH z _ u m (ls l (btoks Bs)) A E T)
     as (R & R0 & Us & b & F & Ge & L & Run & Gap).
   exists R,R0,(Us++Bs),b. split;[exact F|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split.
   + unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (e::t) z (forecast d r (brief (rs,G,Some g,Some gf))) a R) X).
Qed.
Theorem wide_V_unwind ds ss r s n l Rt p c :
 let answer:=Vreceipt ds ss r p in let a:=snd answer in
 wide_separation (child_size ds) p -> lin3e52_even.fzV (S (S p)) 0inf=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists R R0 Bs b, Vrebuilt ds p answer R /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l answer a A E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & Stop). rewrite <-E in Stop.
   destruct (wide_send_V _ _ _ _ _ _ p _ _ A M Stop) as (L0 & dst & Run & Exit).
   set (o:=fst answer). set (v:=vReturn (S (Pnx (dP d))) p
     (reading (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf)))
     (weight (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf)))).
   change (p4 (heightAt o (child_size [d]) p)<=Z.of_nat v)%Z in L0.
   assert (K:(2<=a)%N) by (change (2<=N.of_nat (v+2))%N;lia).
   assert (V:(p4 (p+child_size [d])<=Z.of_N (a-2))%Z).
   { pose proof (compare_p4 (p+child_size [d]) (heightAt o (child_size [d]) p)
       ltac:(unfold heightAt,widthAt;destruct o;lia)).
     change a with (N.of_nat (v+2)). lia. }
   destruct (V_walk o (heightAt o (child_size [d]) p) l Bs v dst Exit)
     as (R & R0 & Us & b & F & Ge & L & Eq & Gap).
   replace v with (N.to_nat (a-2)) in Gap by (change a with (N.of_nat (v+2));lia).
   rewrite Eq in Run.
   exists R,R0,(Us++Bs),b. split;[exact (conj F (conj K V))|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split;[exact Run|].
   rewrite lin3e9_ret.gapsR_app,Gap. exact (restore_row _ _ _ _ _ _ a R X).
 - destruct (IH z _ u m (ls l (btoks Bs)) A E T)
     as (R & R0 & Us & b & F & Ge & L & Run & Gap).
   exists R,R0,(Us++Bs),b. split;[exact F|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split.
   + unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (e::t) z (forecast d r (brief (rs,G,Some g,Some gf))) a R) X).
Qed.
