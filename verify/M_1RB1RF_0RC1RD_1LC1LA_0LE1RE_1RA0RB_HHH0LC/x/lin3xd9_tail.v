From BusyCoq Require TM.
From L3 Require lin3e35_wok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
From Coq Require Import Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3e708_shape lin3e708_spacing lin3f11_trail lin3e26_step lin3e30_gen lin3e35_hcr lin3e707_token lin3e9_inv lin3b2_rle lin3e0_fastphi lin3w24_room.
From L3 Require Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3v09_head.
From L3 Require Import lin3e212_merge lin3e772_index lin3e774_residue lin3f01_enter lin3xd9_head lin3xd9_merge lin3xd9_step.
(* lin3xd9_tail: THE TRAIL OF A PLAN WHOSE HEAD IS THE FULL MERGE (the head merges with train A one landing down).
   head_merged, seriesM, trail_extendM are twins of lin3xe0_trail's (copied: that stage is still in work). *)
Section HeadMerged.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
Lemma head_merged i m o ms n :
  chkS (cqK ka) (2 * p + 2) (p + 6 - 4 * Z.of_nat i) (m + 2) ((m, o) :: ms) = true ->
  (m + 1 <= n)%nat -> expOK i (n + 1) -> capK ka <= tokJ ka (i + 2) (n + 1) ->
  S m = n /\ (1 <= m)%nat /\ capK ka <= tokJ ka (i + 2) (m + 2) /\ trlOK ka (i + 2) (m + 1) (L6K ka) ms.
Proof.
  intros H Hmn Hen Hcn.
  assert (He : expOK i (m + 2)) by (unfold expOK in *; lia).
  cbn [chkS] in H. cbv zeta in H.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply oeq_ok in H5. apply negb_true_iff in H4.
  pose proof He as He'. unfold expOK in He'.
  assert (X2 : 0 <= expZ (i + 2) (m + 2)) by (unfold expZ; lia).
  assert (X3 : 0 <= expZ (i + 2) (m + 3)) by (unfold expZ; lia).
  assert (Ex : p + 6 - 4 * Z.of_nat i - 8 = p + 6 - 4 * Z.of_nat (i + 2)) by lia. rewrite Ex in *.
  assert (B2 : 5 * Y (i + 2) (m + 2) < A).
  { pose proof (crossB_s ka Hk (i + 2) (m + 2) X2) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 2)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat m) in E by (unfold xiZ; lia).
    replace (m + 2 - 2)%nat with m in E by lia. rewrite H3 in E. apply Z.ltb_lt in E. exact E. }
  assert (B3 : A <= 5 * Y (i + 2) (m + 3)).
  { pose proof (crossB_s ka Hk (i + 2) (m + 3) X3) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 3)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat (m + 1)) in E by (unfold xiZ; lia).
    replace (m + 3 - 2)%nat with (m + 1)%nat in E by lia. rewrite H4 in E. apply Z.ltb_ge in E. exact E. }
  assert (Em : S m = n).
  { destruct (Nat.eq_dec (S m) n) as [|Ne]; [assumption|exfalso].
    pose proof (tokJ_anti ka (i + 2) (m + 3) (n + 1) ltac:(lia) ltac:(lia) ltac:(unfold expOK in *; lia)) as An.
    pose proof (proj1 (cross_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3) ltac:(lia)) as Bad. lia. }
  assert (Htl : trlOK ka (i + 2) (m + 1) (L6K ka) ms).
  { apply (chkS_ok ka Hk); [exact H7|unfold expOK; lia|lia]. }
  pose proof (proj2 (cross_Y ka Hk (i + 2) (m + 2) ltac:(lia) X2) B2) as Hcap.
  split; [exact Em|]. split; [lia|]. split; [exact Hcap|exact Htl].
Qed.
End HeadMerged.
Local Open Scope nat_scope.

Definition mergedObjs n h a t : list lin3e108_l1s.obL :=
 let m:=S n in let k:=level n in let i:=i0K k+(a-2) in
 trlO k (i+2) t (L6K k) [] (List.tl (plan k (tailOffset m) (turnsLeft m h-1))).
Definition tailMerged n l h a t (R:list lin3b2_rle.run) dst :=
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 TrL k (a+2*u) (tailSeed m+1) (L6K k) (mergedObjs n h a t) R (residual k (a+2*u) (leftCount m) l) dst.
(* the series behind a merged head: base = no object at all (the head is in the right side), then lin3v21_tight.seriesT's extension *)
Inductive seriesM k n : nat -> nat -> list lin3e108_l1s.obL -> Prop :=
| baseM : 1<=n -> seriesM k n n 1 []
| extendM t u tail m o : seriesM k n t u tail ->
 1<=m -> m+3<=t -> lin3e708_shape.emitted k (L6K k) t m o ->
 seriesM k n (m+1) (S u) (o::tail).
Lemma trail_extendM k n ms :
 3<=k ->
 forall i t u os,
 seriesM k n t u os -> lin3e708_spacing.spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesM k n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (lin3e708_shape.one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendM _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Lemma trlG_six k ms : trlG k (L6K k) ms=L6K k.
Proof. induction ms as [|[m o] ms IH];[reflexivity|exact IH]. Qed.

Theorem finish_cross_merged n l h a t (w:nat) O c :
 let k:=level n in let i:=i0K k+(a-2) in let x:=remT k (i+2) (t+2) in
 7<=k -> 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> valOKh k (i+2) (t+2) ->
 (0<=mergeAim k x)%Z -> (2*mergeAim k x<scale (PK k))%Z -> 4100<=w -> (mergePaid k x<=Z.of_nat w-4)%Z ->
 TrL k a t (L6K k) [] (trainRuns (PK k) w O) (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailMerged n l h a t (mergedR k (tokJ k (i+2) (t+2)) x (N.of_nat w) O) dst /\
  seriesM k t (tailSeed (S n)+1) (turnsLeft (S n) h) (mergedObjs n h a t).
Proof.
 intros k i x K7 A T X N E Y Cp Val Pos Low W41 Room Start.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (K:3<=k) by lia.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (Ex2:expOK (i+2) (t+2)) by (unfold expOK in *;lia).
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffset m) (tailSeed m) v) in Eq,Ck. set (mm:=firstCount k (tailOffset m) (tailSeed m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffset m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by lia.
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists o,plan k (tailOffset m) v=(mm,o)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,o)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (o & Pl & S1).
 destruct (head_merged k K i mm o _ t S1 J Exp Cp) as (Nm & M1 & Cap & Ok).
 pose proof (plan_length k (tailOffset m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] (trainRuns (PK k) w O) (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (E6:L6K k=(6*LpN (PK k))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite <-Nm in Start1. rewrite E6 in Start1.
 assert (E3:mm+3=t+2) by lia.
 destruct (merge_step k _ K F a mm w O _ c A ltac:(lia) M1 ltac:(unfold expOK in *;lia) Cap
   ltac:(rewrite E3;exact Val) ltac:(rewrite E3;exact Pos) ltac:(rewrite E3;exact Low) W41
   ltac:(rewrite E3;exact Room) Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by lia. replace (mm+1) with t in I1 by lia.
 replace (S (S a)) with (a+2) in I1 by lia.
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;lia).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:(lia) ltac:(lia) ltac:(rewrite Ei;unfold expOK in *;lia)
   ltac:(rewrite Ei;replace t with (mm+1) by lia;exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by lia.
 assert (Ser:seriesM k t (tailSeed m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffset m) (tailSeed m) v t B D ltac:(fold mm;lia)) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by lia.
   pose proof (trail_extendM k t ms K (i+2) t 1 [] (baseM k t T) Sp ltac:(unfold expOK in *;lia) Cp ltac:(replace t with (mm+1) by lia;exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by lia. exact Q. }
 split;[|unfold mergedObjs;cbv zeta;fold m k i;replace (turnsLeft m h) with (S v) by lia;replace (S v-1) with v by lia;rewrite Pl;exact Ser].
 unfold tailMerged,mergedObjs. cbv zeta. fold m k i.
 replace (turnsLeft m h) with (S v) by lia. replace (S v-1) with v by lia. rewrite Pl. cbn [List.tl].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by lia. rewrite Ei,Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2*S v) in End by lia. subst rest.
 replace (a+2*S (length ms)) with (a+2*S v) in End by lia. exact End.
Qed.
