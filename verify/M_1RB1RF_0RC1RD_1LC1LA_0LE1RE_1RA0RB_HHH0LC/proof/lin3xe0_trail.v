From L3 Require Import b2_to_e25_far2 e105_to_e707_train e26_to_e485_digits e27_to_xv8_fall e33_to_e115_p10 e477_to_f03_head e708_to_e709_stage
 e708_to_x04_series e74_to_e196_spill e79_to_e455_front e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor e94_to_e134_era f17_to_h93_rows
 v16_to_xt6_lser v20_to_xm9_room.
From BusyCoq Require TM.
From L3 Require lin3xe0_num lin3e9_inv lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e36_res lin3e108_l1s lin3e9_unit lin3e368_origin lin3e705_end lin3e134_tok lin3e134_pat lin3e478_seed.
Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast
 lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat lin3e108_l1b
 lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
From Coq Require Import Bool.
From L3 Require lin3b1_jump lin3e93_sweep lin3xe0_step lin3v09_head.
Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step lin3v09_head.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The trail of a plan whose head is a late lean unit (counterpart of lin3v09_head.exact_ready / finish_cross_room and
   lin3v21_tight.one_tight).  Premises on the token t2 = tokJ k (i+2) (t+2) of the last trail marker: lateEdge on its amount.
   The head is at the top depth PK-1 and the count is tight (both proved from lateEdge and the crossing at (i+2, t+1)). *)
Section HeadLate.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
Lemma head_late i m o ms n :
  chkS (cqK ka) (2 * p + 2) (p + 6 - 4 * Z.of_nat i) (m + 2) ((m, o) :: ms) = true ->
  (m + 1 <= n)%nat -> expOK i (n + 1) -> capK ka <= tokJ ka (i + 2) (n + 1) -> 6 * p4 (PK ka) < tokJ ka (i + 2) (n + 2) ->
  S m = n /\ (1 <= m)%nat /\ o = Some (PK ka - 1)%nat /\ (lin3e35_wok.hK ka <= PK ka - 1)%nat /\
  capK ka <= tokJ ka (i + 2) (m + 2) /\
  2 * 4 ^ Z.of_nat (S (PK ka - 1)) + 27 <= tokJ ka (i + 2) (m + 3) /\
  tokJ ka (i + 2) (m + 3) <= 3 * (UKg (PK ka - 1) - Z.of_N (RloN (PK ka - 1))) + 14 /\
  trlOK ka (i + 2) (m + 1) (L6K ka) ms.
Proof.
  intros H Hmn Hen Hcn Hbig.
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
  replace (n + 2)%nat with (m + 3)%nat in Hbig by lia. clear Hen Hcn.
  assert (EV : o = vdT ka (i + 2) (m + 3)).
  { rewrite (vdT_s ka Hk (i + 2) (m + 3) X3). rewrite H5. f_equal; [unfold xiZ; lia|lia]. }
  assert (Htl : trlOK ka (i + 2) (m + 1) (L6K ka) ms).
  { apply (chkS_ok ka Hk); [exact H7|unfold expOK; (clear - H1 He';lia)|(clear;lia)]. }
  pose proof (proj2 (cross_Y ka Hk (i + 2) (m + 2) ltac:(lia) X2) B2) as Hcap.
  pose proof (proj1 (proj2 (lin3e707_token.large_scale ka Hk))) as Bp. pose proof (proj2 (proj2 (lin3e707_token.large_scale ka Hk))) as Bq'.
  split; [exact Em|]. split; [lia|]. rewrite EV. unfold vdT, fullB. destruct (Z.leb_spec (4 * A) (15 * Y (i + 2) (m + 3))) as [F|NF].
  - exfalso. pose proof (proj2 (full_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3) F). lia.
  - destruct (lean_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3 B3 NF) as (W1 & W2 & K1 & K2).
    set (K := Klean ka (i + 2) (m + 3)) in *.
    pose proof (p_big ka Hk) as Hp. pose proof (pK_big ka ltac:(clear - Hk;lia)) as Hpk.
    assert (HK1 : (1 <= K)%nat) by lia.
    pose proof (UKg_lo K HK1) as HU.
    assert (HKP : (K < PK ka)%nat) by (unfold PK, pK in *; lia).
    assert (EK : K = (PK ka - 1)%nat).
    { destruct (Nat.eq_dec K (PK ka - 1)) as [|Ne]; [assumption|exfalso].
      pose proof (lin3e35_hcr.pow4_L K) as E1. rewrite p4_eq in Hbig.
      assert (E2 : 4 * 4 ^ Z.of_nat (S K) <= 4 ^ Z.of_nat (PK ka)).
      { replace (4 * 4 ^ Z.of_nat (S K)) with (4 ^ Z.of_nat (S (S K))) by (rewrite (Nat2Z.inj_succ (S K)), Z.pow_succ_r by (clear - HK1 K;lia); reflexivity).
        apply Z.pow_le_mono_r; lia. }
      lia. }
    rewrite <- EK. split; [reflexivity|].
    split; [unfold lin3e35_wok.hK; destruct (Nat.odd ka); (clear - EK H1 HK1 Hp Hpk K K1;lia)|]. split; [exact Hcap|]. split; [exact W1|].
    split; [unfold RloN; clear - W2 HU; lia|exact Htl].
Qed.
End HeadLate.
Local Open Scope nat_scope.

Definition lateObjs n h a t : list lin3e108_l1s.obL :=
 let m:=S n in let k:=level n in let i:=i0K k+(a-2) in
 trlO k (i+2) t (L6K k) [] (List.tl (plan k (tailOffset m) (turnsLeft m h-1))).
Definition tailLate n l h a t (R:list lin3b2_rle.run) dst :=
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 TrL k (a+2*u) (tailSeed m+1) (L6K k) (lateObjs n h a t) R (residual k (a+2*u) (leftCount m) l) dst.

(* The series behind a late head. The base case has no object at all (the head is in the right side); the step is that of lin3v21_tight. *)
Inductive seriesL k n : nat -> nat -> list lin3e108_l1s.obL -> Prop :=
| baseL : 1<=n -> seriesL k n n 1 []
| extendL t u tail m o : seriesL k n t u tail ->
 1<=m -> m+3<=t -> lin3e708_shape.emitted k (L6K k) t m o ->
 seriesL k n (m+1) (S u) (o::tail).
Lemma trail_extendL k n ms :
 3<=k ->
 forall i t u os,
 seriesL k n t u os -> lin3e708_spacing.spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesL k n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (lin3e708_shape.one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendL _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Lemma trlG_six k ms : trlG k (L6K k) ms=L6K k.
Proof. induction ms as [|[m o] ms IH];[reflexivity|exact IH]. Qed.

Theorem finish_cross_late n l h a t R R2 Hw c :
 let k:=level n in let i:=i0K k+(a-2) in
 6<=k -> 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xe0_num.lateEdge k (Yq k (i+2) (t+2)) ->
 Hw=(6*lin3e0_fastphi.LpF (PK k-1))%N ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR [Hw] (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailLate n l h a t (lateObj k (tokJ k (i+2) (t+2)) (L6K k) Hw R2) dst /\
  seriesL k t (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a t).
Proof.
 intros k i K7 A T X N E Y Cp Le HwE ER Start.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (K:3<=k) by lia.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;(clear - A L X k m u;lia)).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;(clear - A E L T Z i k m;lia)).
 assert (Ex2:expOK (i+2) (t+2)) by (unfold expOK in *;lia).
 pose proof (lin3xe0_num.late_window k K7 (i+2) (t+2) ltac:(lia) Ex2 Le) as W. cbv zeta in W.
 destruct W as (D3 & W1 & W2 & W3 & W4 & (W5 & W5') & _ & W6 & _).
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffset m) (tailSeed m) v) in Eq,Ck. set (mm:=firstCount k (tailOffset m) (tailSeed m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffset m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by lia.
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists o,plan k (tailOffset m) v=(mm,o)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,o)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (o & Pl & S1).
 destruct (head_late k K i mm o _ t S1 J Exp Cp W6) as (Nm & M1 & Eo & Hh & Cap & Lo & Hi & Ok).
 replace (mm+3) with (t+2) in Lo,Hi by (clear - A Nm k mm;lia).
 pose proof (plan_length k (tailOffset m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by (clear - A L N k m; lia).
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] R (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (G4:(4096<=L6K k)%N).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (proj1 (lin3xe0_num.a_big k K7)) as Ab.
   set (x:=(2^pK k)%Z) in *. clearbody x.
   assert (X1:(x<=x*x)%Z) by (apply Z.le_mul_diag_r;(clear - Ab; lia)).
   assert (X2:(x*x<=x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   assert (X3:(x*x*x<=x*x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   clear - Sx Ab X1 X2 X3. lia. }
 assert (HwZ:Z.of_N Hw=(6*Z.of_N (LpN (PK k-1)))%Z) by (rewrite HwE,N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
 assert (P4n:(0<=p4 (P0K k))%Z) by (pose proof (proj1 (proj2 (lin3e707_token.large_scale k K)));(clear - H0 k;lia)).
 destruct (late_step k _ K F a t mm (L6K k) R R2 Hw _ c A ltac:((clear - A HwE HwZ Len UU k m ms; lia)) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);exact Lo) ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);exact W1) ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);exact W2)
   ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);exact W3)
   ltac:(replace (mm+3) with (t+2) by (clear - A HwE HwZ Nm k mm; lia);rewrite HwZ;exact (Z.le_trans _ _ _ P4n W5)) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by (clear - A HwE HwZ Nm k mm;lia). replace (mm+1) with t in I1 by (clear - A HwE HwZ Nm k mm;lia).
 replace (S (S a)) with (a+2) in I1 by (clear;lia).
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;(clear - A HwE HwZ k;lia)).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:((clear - A; lia)) ltac:((clear - A HwE HwZ Len k ms; lia)) ltac:(rewrite Ei;unfold expOK in *;(clear - Exp i; lia))
   ltac:(rewrite Ei;replace t with (mm+1) by (clear - A HwE HwZ Nm k mm; lia);exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by (clear - A HwE HwZ Nm k mm;lia).
 assert (Ser:seriesL k t (tailSeed m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffset m) (tailSeed m) v t B D ltac:(fold mm;(clear - Nm mm;lia))) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by (clear - A HwE HwZ Nm k mm;lia).
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;(clear - Exp i; lia)) Cp ltac:(replace t with (mm+1) by (clear - A HwE HwZ Nm k mm; lia);exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by (clear - A HwE HwZ Len k ms;lia). exact Q. }
 split;[|unfold lateObjs;cbv zeta;fold m k i;replace (turnsLeft m h) with (S v) by (clear - A HwE HwZ UU k m; lia);replace (S v-1) with v by (clear - A HwE HwZ Len k ms; lia);rewrite Pl;exact Ser].
 unfold tailLate,lateObjs. cbv zeta. fold m k i.
 replace (turnsLeft m h) with (S v) by (clear - A HwE HwZ UU k m;lia). replace (S v-1) with v by (clear - A HwE HwZ Len k ms; lia). rewrite Pl. cbn [List.tl].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by (clear - A HwE HwZ Nm k mm;lia). rewrite Ei,Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2*S v) in End by (clear - A HwE HwZ Len k ms; lia). subst rest.
 replace (a+2*S (length ms)) with (a+2*S v) in End by (clear - A HwE HwZ Len k ms; lia). exact End.
Qed.
