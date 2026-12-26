From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3d25_train lin3e107_cfold lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e51_sweepv lin3e608_fold lin3e709_render lin3e709_stage lin3e714_unit lin3e758_cash lin3e758_cost lin3e758_law lin3e758_meter lin3e760_motion lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_foldw.
Import ListNotations.
From L3 Require Import lin3e51_sweepv lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e758_cost lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e683_rank.rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV.
From L3 Require Import lin3e608_fold lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
From L3 Require Import lin3e758_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent cash delta expense.
From L3 Require Import lin3e758_meter lin3e714_unit lin3e136_foldv lin3e93_sweep lin3e760_motion lin3e709_stage lin3e709_render lin3e758_cash lin3e758_cost lin3e107_cfold lin3e96_ind.
Local Open Scope nat_scope.
Definition StepM (s:sst) (obj:side->side) (len:nat) (e:sst) : Prop :=
 StepOKC s obj len e /\ (valid s -> expense s len e).
Lemma StepM_trans s o1 a1 s1 o2 a2 s2 :
 StepM s o1 a1 s1 -> StepM s1 o2 a2 s2 -> StepM s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof.
 intros [A C] [B D]. split;[exact (StepOKC_trans _ _ _ _ _ _ _ A B)|].
 intro Vs. exact (plus_cost _ _ _ _ _ (C Vs) (D (stay_valid _ _ _ _ Vs A))).
Qed.
Lemma trainM_ok hs s s' : vtrain s hs=Some s' -> StepM s (lin3d25_train.trainR (List.map N.to_nat hs)) (tlenN hs) s'.
Proof. intro H. split;[exact (vtrainC_ok _ _ _ H)|]. intro Vs. exact (train_cost _ _ _ Vs H). Qed.
Lemma fullM_motion s gs y d : vobj s (OA gs y)=Some d -> StepM s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro H. split;[exact (full_motion _ _ _ _ H)|]. intro Vs. exact (full_cost _ _ _ _ Vs H). Qed.
Lemma wordM_law k o s d : vobj s (view k o)=Some d -> StepM s (wordSide k o) (olen [view k o]) d.
Proof. intro H. split;[exact (word_law _ _ _ _ H)|]. intro Vs. exact (full_cost _ _ _ _ Vs H). Qed.
Lemma vobjXM_ok s o s' : vobjX s o=Some s' -> StepM s (fun r=>objsV [o] r) (olen1 o) s'.
Proof.
 intro H. split;[exact (vobjXC_ok _ _ _ H)|]. intro Vs.
 replace (olen1 o) with (olen [o]) by (cbn [olen];lia).
 rewrite <-olenZ_O,<-ilenW_O,<-ilenV_W.
 apply sweep_cost;[exact Vs|]. apply vsweepV_W,vsweepZ_W,vsweepX_Z.
 cbn [vsweepX]. rewrite H. reflexivity.
Qed.
Lemma vitemVM_ok s it s' : vitemV s it=Some s' -> StepM s (itemV it) (ilenV1 it) s'.
Proof. intro H. split;[exact (vitemVC_ok _ _ _ H)|]. intro Vs. exact (item_cost _ _ _ Vs H). Qed.
Lemma sweepM_lawCV its s s' : vsweepV s its=Some s' -> StepM s (itemsV its) (ilenV its) s'.
Proof. intro H. split;[exact (sweep_lawCV _ _ _ H)|]. intro Vs. exact (sweep_cost _ _ _ Vs H). Qed.
Definition metAt (M:Z) (n:nat) (P:sst->Prop) (obj:side->side) (c:Q*tape) : Prop :=
 exists s W G t, P s /\ Rep s W G /\ c=counted n s W G t obj /\ meter M s W G t.
Lemma met_weaken M n (P Q:sst->Prop) obj c : (forall s,P s -> Q s) -> metAt M n P obj c -> metAt M n Q obj c.
Proof. intros H (s & W & G & t & A & B). exists s,W,G,t. exact (conj (H s A) B). Qed.
Theorem met_step M n (P Q:sst->Prop) (obj obj2:side->side) c :
 (forall s,P s -> exists o len e,StepM s o len e /\ Q e /\ obj 0inf=o (obj2 0inf)) ->
 metAt M n P obj c -> exists dst,c -[tm]->* dst /\ metAt M n Q obj2 dst.
Proof.
 intros H (s & W & G & t & A & Rp & -> & Mt).
 destruct (H s A) as (o & len & e & [Run Cost] & Qe & E).
 destruct (Run W G Rp (Lpin n) t (obj2 0inf)) as (W' & G' & t' & Rp' & X & Eq).
 unfold counted. rewrite E. eexists. split;[exact X|].
 exists e,W',G',t'. split;[exact Qe|]. split;[exact Rp'|]. split;[reflexivity|].
 exact (meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ G Rp))) Eq).
Qed.
