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
From L3 Require lin3f27_link lin3xe0_num lin3xv3_lwin.
From L3 Require lin3e708_shape lin3e708_spacing lin3f11_trail lin3e26_step lin3e30_gen lin3e35_hcr lin3e707_token lin3e9_inv lin3b2_rle lin3e0_fastphi lin3w24_room.
From L3 Require Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step lin3v09_head lin3xv3_lstep lin3xe0_trail.
Local Open Scope nat_scope.
(* lin3xv3_ltrail (gen_ltrail.py): THE TRAIL OF A PLAN WHOSE HEAD IS A LATE LEAN UNIT AT DEPTH e0: lin3xe0_trail.finish_cross_late with lateWin (lin3xv3_lwin) in place of lateEdge. *)
Theorem finish_cross_lateE e0 n l h a t R R2 Hw c :
 let k:=level n in let i:=i0K k+(a-2) in
 7<=k -> 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xv3_lwin.lateWin k e0 (tokJ k (i+2) (t+2)) ->
 Hw=(6*lin3e0_fastphi.LpF (PK k-1))%N ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR [Hw] (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailLate n l h a t (lateObjE k e0 (tokJ k (i+2) (t+2)) (L6K k) Hw R2) dst /\
  seriesL k t (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a t).
Proof.
 intros k i K7 A T X N E Y Cp Le HwE ER Start.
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
 pose proof (lin3xv3_lwin.late_windowE k K7 (i+2) (t+2) e0 ltac:(lia) Ex2 Le) as W. cbv zeta in W.
 destruct W as (D3 & W1 & W2 & W3 & W4 & (W5 & W5') & _ & W6 & _ & E03 & _).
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
 replace (mm+3) with (t+2) in Lo,Hi by lia.
 pose proof (plan_length k (tailOffset m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] R (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (G4:(4096<=L6K k)%N).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (proj1 (lin3xe0_num.a_big k K7)) as Ab.
   set (x:=(2^pK k)%Z) in *. clearbody x.
   assert (X1:(x<=x*x)%Z) by (apply Z.le_mul_diag_r;lia).
   assert (X2:(x*x<=x*x*x)%Z) by (apply Z.le_mul_diag_r;lia).
   assert (X3:(x*x*x<=x*x*x*x)%Z) by (apply Z.le_mul_diag_r;lia).
   clear - Sx Ab X1 X2 X3. lia. }
 assert (HwZ:Z.of_N Hw=(6*Z.of_N (LpN (PK k-1)))%Z) by (rewrite HwE,N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
 assert (P4n:(0<=p4 (P0K k))%Z) by (pose proof (proj1 (proj2 (lin3e707_token.large_scale k K)));lia).
 destruct (late_stepE k _ K F e0 a t mm (L6K k) R R2 Hw _ c E03 A ltac:(lia) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by lia;exact Lo) ltac:(replace (mm+3) with (t+2) by lia;exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by lia;exact W1) ltac:(replace (mm+3) with (t+2) by lia;exact W2)
   ltac:(replace (mm+3) with (t+2) by lia;exact W3)
   ltac:(replace (mm+3) with (t+2) by lia;rewrite HwZ;exact (Z.le_trans _ _ _ P4n W5)) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by lia. replace (mm+1) with t in I1 by lia.
 replace (S (S a)) with (a+2) in I1 by lia.
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;lia).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:(lia) ltac:(lia) ltac:(rewrite Ei;unfold expOK in *;lia)
   ltac:(rewrite Ei;replace t with (mm+1) by lia;exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by lia.
 assert (Ser:seriesL k t (tailSeed m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffset m) (tailSeed m) v t B D ltac:(fold mm;lia)) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by lia.
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;lia) Cp ltac:(replace t with (mm+1) by lia;exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by lia. exact Q. }
 split;[|unfold lateObjs;cbv zeta;fold m k i;replace (turnsLeft m h) with (S v) by lia;replace (S v-1) with v by lia;rewrite Pl;exact Ser].
 unfold tailLate,lateObjs. cbv zeta. fold m k i.
 replace (turnsLeft m h) with (S v) by lia. replace (S v-1) with v by lia. rewrite Pl. cbn [List.tl].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by lia. rewrite Ei,Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2*S v) in End by lia. subst rest.
 replace (a+2*S (length ms)) with (a+2*S v) in End by lia. exact End.
Qed.
