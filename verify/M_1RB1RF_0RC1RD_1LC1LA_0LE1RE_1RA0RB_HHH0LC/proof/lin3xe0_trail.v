From L3 Require Import b2_to_s3_walk c4_to_e30_gen c6_to_z09_h2 e0_to_e0_fastphi e108_to_xv8_fall e134_to_i06_rear e137_to_e293_walk
 e21_to_e196_balance e227_to_e373_lift e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e478_to_e478_gen e478_to_f03_fits e556_to_i44_tape
 e702_to_xu6_ser e708_to_v21_tight e83_to_e105_model e89_to_e493_accept e89_to_e701_range e94_to_e134_era e9_to_e16_pi f01_to_f03_head.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require lin3e221_loop lin3e35_kap lin3e108_l1s.
Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require lin3e705_trail lin3e705_end lin3e134_tok lin3e134_pat lin3e478_seed.
Import lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3f01_tight lin3e134_tok lin3e134_pat
 lin3e134_end lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
From Coq Require Import Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3e9_inv.
From L3 Require lin3b1_jump lin3e93_sweep lin3h94_tail lin3v09_head lin3xv8_fstep.
Import lin3e89_tokj lin3e93_sweep lin3e108_end lin3h94_tail lin3v09_head lin3xv8_fall lin3xv8_fstep lin3x04_series.
Export lin3x04_series.
(* The trail of a plan whose head is a late lean unit (counterpart of lin3v09_head.exact_ready / cross_core and
   lin3v21_tight.one_tight).  The head is at the top depth PK-1 and the count is tight. *)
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
  intros H Hmn Hen Hcn Hbig. destruct (lin3v09_head.head_read ka Hk i m o ms H ltac:(unfold expOK in *; lia)) as (M & (Lo & Hcap) & Htl & Dis).
  assert (Em : S m = n).
  { destruct (Nat.eq_dec (S m) n) as [|Ne]; [assumption|exfalso].
    pose proof (tokJ_anti ka (i + 2) (m + 3) (n + 1) ltac:(lia) ltac:(lia) ltac:(unfold expOK in *; lia)) as An. lia. }
  replace (n + 2)%nat with (m + 3)%nat in Hbig by lia. split; [exact Em|]. split; [exact M|].
  destruct (lin3e707_token.large_scale ka Hk) as (_ & Bp & Bq). destruct Dis as [(_ & F)|(K & -> & HK & Hh & W1 & W2)]; [exfalso; lia|].
  assert (EK : K = (PK ka - 1)%nat).
  { destruct (Nat.eq_dec K (PK ka - 1)) as [|Ne]; [assumption|exfalso].
    pose proof (lin3e35_hcr.pow4_L K) as E1. pose proof (UKg_gen K (proj1 HK)) as EU. rewrite p4_eq in Hbig, Bp, Bq.
    assert (E2 : 4 * 4 ^ Z.of_nat (S K) <= 4 ^ Z.of_nat (PK ka)).
    { rewrite <- Z.pow_succ_r, <- Nat2Z.inj_succ by lia. apply Z.pow_le_mono_r; lia. }
    clear - E1 EU E2 W2 Hbig Bp Bq. lia. }
  rewrite <- EK. repeat (split; [first [reflexivity|assumption]|]). exact Htl.
Qed.
End HeadLate.
Local Open Scope nat_scope.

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

(* the deficit of the head falls on the gaps Hs, and the token is large *)
Definition headOK k (t:Z) (Hs bs:list N) (Lf:nat) (g:N) : Prop :=
 let df:=(4*((t-14)/3)+12-Z.of_N (L6K k))%Z in (0<=df<=UKg (PK k-1) /\ Fall (PK k-1) df Hs bs Lf g [] /\ 6*p4 (PK k)<t)%Z.
(* the objects and the finished trail of a late crossing, for either origin of the pairs *)
Definition lateObjsO o n h a t : list lin3e108_l1s.obL :=
 let m:=S n in let k:=level n in trlO k (i0K k+(a-2)+2) t (L6K k) [] (List.tl (plan k (tailOffsetO o m) (turnsLeftO o m h-1))).
Definition tailLateO o n l h a t (R:list lin3b2_rle.run) dst :=
 let m:=S n in let k:=level n in let u:=turnsLeftO o m h in
 TrL k (a+2*u) (tailSeedO o m+1) (L6K k) (lateObjsO o n h a t) R (residual k (a+2*u) (leftCountO o m) l) dst.
(* the trail of a plan whose head falls any number of times; train A loses its first length Hs markers (the premise on den R) *)
Theorem cross_fall o Hs bs Lf g n l h a t R R2 c :
 let k:=level n in let i:=i0K k+(a-2) in
 6<=k -> 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> headOK k (tokJ k (i+2) (t+2)) Hs bs Lf g ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR Hs (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailLateO o n l h a t (fallObjE k (tokJ k (i+2) (t+2)) bs Lf g [] R2) dst /\
  seriesL k t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (lateObjsO o n h a t).
Proof.
 intros k i K7 A T X N E Y Cp Le ER Start.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by lia.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 destruct Le as (Dr & Fl & W6).
 destruct (all_schedules k (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffsetO o m) (tailSeedO o m) v) in Eq,Ck. set (mm:=firstCount k (tailOffsetO o m) (tailSeedO o m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffsetO o m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by (clear - A H i k m;lia).
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists op,plan k (tailOffsetO o m) v=(mm,op)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,op)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (op & Pl & S1).
 destruct (head_late k K i mm op _ t S1 J Exp Cp W6) as (Nm & M1 & Eo & Hh & Cap & Lo & Hi & Ok).
 replace (mm+3) with (t+2) in Lo,Hi by (clear - A Nm k mm;lia).
 pose proof (plan_length k (tailOffsetO o m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by (clear - A L N k m;lia).
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] R (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (G4:(4096<=L6K k)%N).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (proj1 (lin3xe0_num.a_big k K7)) as Ab.
   set (x:=(2^pK k)%Z) in *. clearbody x.
   assert (X1:(x<=x*x)%Z) by (apply Z.le_mul_diag_r;(clear - Ab;lia)).
   assert (X2:(x*x<=x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   assert (X3:(x*x*x<=x*x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   clear - Sx Ab X1 X2 X3. lia. }
 destruct (fall_stepE k _ K F a t mm (L6K k) R R2 _ _ _ _ _ _ c A ltac:((clear - A Len UU k m ms; lia)) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Lo) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Dr) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Fl) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by (clear - A Nm k mm;lia). replace (mm+1) with t in I1 by (clear - A Nm k mm;lia).
 replace (S (S a)) with (a+2) in I1 by (clear;lia).
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;(clear - A k; lia)).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:((clear - A; lia)) ltac:((clear - A Len k ms; lia)) ltac:(rewrite Ei;unfold expOK in *;(clear - Exp i; lia))
   ltac:(rewrite Ei;replace t with (mm+1) by (clear - A Nm k mm; lia);exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by (clear - A Nm k mm;lia).
 assert (Ser:seriesL k t (tailSeedO o m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffsetO o m) (tailSeedO o m) v t B D ltac:(fold mm;(clear - Nm mm;lia))) as Sp.
   rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by (clear - Nm;lia).
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;(clear - Exp i;lia)) Cp ltac:(replace t with (mm+1) by (clear - A Nm k mm;lia);exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by (clear - A Len k ms;lia). exact Q. }
 split;[|unfold lateObjsO;cbv zeta;fold m k i;replace (turnsLeftO o m h) with (S v) by (clear - A UU k m; lia);
   replace (S v-1) with v by (clear - A Len k ms; lia);rewrite Pl;exact Ser].
 unfold tailLateO,lateObjsO. cbv zeta. fold m k i.
 replace (turnsLeftO o m h) with (S v) by (clear - A UU k m;lia). replace (S v-1) with v by (clear - A Len k ms;lia). rewrite Pl. cbn [List.tl].
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by (clear - A Nm k mm;lia). rewrite Ei,Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2*S v) in End by (clear - A Len k ms;lia). subst rest.
 replace (a+2*S (length ms)) with (a+2*S v) in End by (clear - A Len k ms;lia). exact End.
Qed.
