From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e233_mark lin3e233_train.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e20_asc lin3e9_inv lin3e279_rows lin3e20_zone lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3e242_fall lin3e292_price lin3e403_odd lin3e96_ind lin3e366_train lin3e401_scale lin3e359_return lin3e203_ret lin3e409_rows lin3e422_cap lin3e422_light lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition priced_train ds e p v R :=
 installed_train ds e p v R /\ (Z.of_nat v<=16*p4 (height ds e p))%Z.
Theorem priced_rebuild ds ss r s n l Rt e b p c :
 scales3 (child_size ds) (e-2) ->
 far_scale (sizeD (child_size ds) (e-2)) p ->
 (power e<=Z.of_nat b<=p4 (z3 (child_size ds) (e-2)))%Z ->
 b mod 4=1 ->
 mk6 *> trainE e b (farS (FarO (S (S p))))=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r s n l Rt c ->
 exists R Bs v, priced_train ds e p v R /\ ge2 Bs /\
 c -[tm]->+ exit4 (height ds e p) (ls l (btoks Bs)) v 0 0inf /\
 gapsR Bs ([S0]^^(v-2) *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r (N.of_nat v) R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H Size B One E Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|f t].
 - destruct T as (-> & T). rewrite <-E in T.
   pose proof (proj1 (proj2 T)) as M.
   destruct (odd_exit (S (Pnx (dP d))) e p b c _ _ _ _ H Size B (proj1 Z0) T) as (dst & Path & Sent).
   pose proof (proj2 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ Z0)) as W.
   unfold light_rows,light in Light. cbn [brief] in Light. rewrite W in Light.
   destruct (bounded_return _ _ _ _ _ _ _ _ H M Size (proj2 B) Light One Sent)
      as (v & -> & Low & Price & Max).
   destruct (finite_after (height [d] e p)) as (R & F).
   exists R,Bs,v. split;[exact (conj (conj F (conj Low Price)) Max)|].
   split;[exact Y|]. split;[exact Path|].
   replace (v-2) with (N.to_nat (N.of_nat v-2)) by lia.
   exact (restore_row _ _ _ _ _ _ (N.of_nat v) R X).
 - destruct u as [|z zs];[contradiction|].
   destruct (IH (z::zs) _ _ _ _ H Size B One E Light T)
     as (R & Us & v & F & Ge & Run & Gap).
   exists R,(Us++Bs),v. split;[exact F|]. split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf a m Z0).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (f::t) (z::zs) (forecast d r (brief (rs,G,Some g,Some gf))) (N.of_nat v) R) X).
Qed.
