From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e233_mark.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e20_asc lin3e9_inv lin3e279_rows lin3e20_zone lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3e25_body lin3e197_span lin3e292_price lin3m2_ahalf lin3e426_rows lin3e428_train lin3e422_light lin3e93_sweep.
Local Open Scope nat_scope.
Definition capped_bare ds h v R := installed_bare ds h v R /\ (Z.of_N v<=4*p4 (bare_size ds h))%Z.
Theorem bounded_rebuild ds ss r s n l Rt h c :
 scales3 (child_size ds) (h-2) ->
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
   destruct (bounded_train (S (Pnx (dP d))) h c _ _ _ _ H (proj1 Z0) Light T) as (v & Low & Price & Max & Path).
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
