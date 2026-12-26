From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3c3_marker lin3e107_cfold lin3e190_merge lin3e197_span lin3e233_end lin3e233_middle lin3e233_pass lin3e233_word lin3e246_phase lin3e247_paid lin3e366_train lin3e403_odd lin3e403_word lin3e426_down lin3e426_train lin3t_round lin3e428_rows lin3b2_rle lin3c9_glue lin3e20_asc lin3e20_zone lin3e223_place lin3e230_cost lin3e257_budget lin3e258_forecast lin3e25_body lin3e277_rows lin3e279_rows lin3e280_gap lin3e292_price lin3e41_tow lin3e422_light lin3e426_rows lin3e9_inv lin3e9_ret lin3m2_ahalf lin3e628_mark lin3e628_charge lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_bounded_train q h c l s m G :
 wide_scales3 q (h-2) ->
 (s<=2*LpN q)%N ->
 (Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8*p4 q)%Z ->
 stoppedOdd q (mk6 *> lin3e197_span.behind h 0 0inf) c l s m G ->
 exists a, (2<=a)%N /\ (p4 (sizeD q (h-2))<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 (sizeD q (h-2)))%Z /\ c -[tm]->+ bare (sizeD q (h-2)) l a.
Proof.
 intros A L0 Bound (Hit & M & ->). set (p:=h-2) in *.
 set (I:=atOdd q s G) in *.
 destruct (odd_word_size q _ _ s G ltac:(destruct A;lia) Hit M) as (X & R & Width & C).
 assert (B:(p4 p<=Z.of_nat (paid4 p))%Z) by (rewrite paid4_eq;lia).
 rewrite C. replace h with (S (S p)) by (unfold p in *;destruct A;lia).
 rewrite (tail_blank p (paid4 p)).
 match goal with |- context [cfgS _ _ _ ?j _] =>
   destruct (vobjXC_ok _ _ _ (wide_end3 q p I (paid4 p) A M B) X _ R l j 0inf)
     as (W & Z & u & Y & Run & T) end.
 rewrite Nat2N.id in Run,T.
 pose proof (stop_room (FO q t1) s (N.to_nat G) (N.to_nat m) (or_intror eq_refl) L0) as Room.
 cbn [clS firstOdd lin3e233_end.after3] in T. rewrite <-Width in T.
 match type of T with _ = ?j + _ =>
 replace j with (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) in T by (clear - Room;lia) end.
 assert (Cost:(Z.of_nat (full KE [] W u (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z).
 { unfold full. rewrite T,Nat2Z.inj_add. apply Z.add_le_mono_r. exact Bound. }
 destruct (wide_bounded_after q p I W Z u l A M Y Cost) as (a & L & Price & Max & Path).
 exists a. exact (conj L (conj Price (conj Max (evstep_progress_trans _ _ _ _ Run Path)))).
Qed.
Theorem wide_bounded_rebuild ds ss r s n l Rt h c :
 wide_scales3 (child_size ds) (h-2) ->
 mk6 *> lin3e197_span.behind h 0 0inf=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r s n l Rt c ->
 exists R Bs v, capped_bare ds h v R /\ ge2 Bs /\
 c -[tm]->+ Walk l Bs v R /\
 gapsR Bs ([S0]^^(N.to_nat (v-2)) *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r v R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H E Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|f t].
 - destruct T as (-> & T). rewrite <-E in T.
   pose proof (proj2 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ Z0)) as W.
   unfold light_rows,light in Light. cbn [brief] in Light. rewrite W in Light.
   destruct (wide_bounded_train (S (Pnx (dP d))) h c _ _ _ _ H (proj1 Z0) Light T) as (v & Low & Price & Max & Path).
   assert (F:Fin (WOv (bare_size [d] h) *> 0inf)).
   { apply Fin_app. exists (@nil run). reflexivity. }
   destruct F as (R & F).
   exists R,Bs,v. split;[exact (conj (conj F (conj Low Price)) Max)|].
   split;[exact Y|]. split;[unfold Walk;rewrite <-F;exact Path|].
   exact (restore_row _ _ _ _ _ _ v R X).
 - destruct u as [|z zs];[contradiction|].
   destruct (IH (z::zs) _ _ _ _ H E Light T)
     as (R & Us & v & F & Ge & Run & Gap).
   exists R,(Us++Bs),v. split;[exact F|]. split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold Walk. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf a m Z0).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (f::t) (z::zs) (forecast d r (brief (rs,G,Some g,Some gf))) v R) X).
Qed.
