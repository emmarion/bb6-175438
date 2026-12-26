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
From L3 Require lin3f27_link lin3xe0_num lin3xv3_lwin lin3xv8_fall lin3xw6_chain.
From L3 Require lin3e708_shape lin3e708_spacing lin3f11_trail lin3e26_step lin3e30_gen lin3e35_hcr lin3e707_token lin3e9_inv lin3b2_rle lin3e0_fastphi lin3w24_room.
From L3 Require Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step lin3v09_head lin3xv8_fstep lin3xe0_trail.
Local Open Scope nat_scope.
From L3 Require Import lin3h05_origin lin3h94_tail lin3h94_fold lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class lin3e308_test.
From L3 Require lin3f01_enter lin3ya9_plan lin3ya9_site lin3xw6_site lin3xw6_trail lin3f12_gap lin3f01_enter lin3f15_child lin3e105_skel lin3e51_wakef lin3xv3_num lin3i39_tail lin3e222_pair lin3e36_resK lin3e96_ind lin3e17_val.
(* lin3ya9_ltrail: THE LATE AND NESTED LATE CROSSFOUR SITE FOR ANY ORIGIN OF THE PAIRS (o = true is the line), any Fall chain.
   finish_cross_fallO : lin3xw6_trail.finish_cross_fallE with the origin free, the result written as an ORDINARY trail one pair further (tailAtO at S h, head token L6K, the late object in the rear);
   four_fallO         : from lin3i39_tail.beforeShiftO (lin3ya9_site.four_slot) to that trail, below 60/13.  No register, no level cap. *)
Theorem finish_cross_fallO o Hs bs Lf g n l h a t R R2 c :
 let k:=level n in let i:=i0K k+(a-2) in
 7<=k -> 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*S h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xw6_chain.headOK k (tokJ k (i+2) (t+2)) Hs bs Lf g ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR Hs (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l (S h) (a+2) t (L6K k) (fallObjE k (tokJ k (i+2) (t+2)) bs Lf g [] R2) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL k t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlanO o n (S h))).
Proof.
 intros k i K7 A T X N0 E Y Cp Le ER Start.
 set (m:=S n) in *. assert (N:2*h+4<=cntA m o) by (clear - N0;lia). destruct (turns_specO o m (S h) N0) as (U1 & L1). set (u1:=turnsLeftO o m (S h)) in *. set (u:=turnsLeftO o m h) in *.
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
 assert (Ex2:expOK (i+2) (t+2)) by (unfold expOK in *;lia).
 destruct Le as (Dr & Fl & W6).
 destruct (all_schedules k (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffsetO o m) (tailSeedO o m) v) in Eq,Ck. set (mm:=firstCount k (tailOffsetO o m) (tailSeedO o m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffsetO o m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by lia.
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists op,plan k (tailOffsetO o m) v=(mm,op)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,op)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (op & Pl & S1).
 destruct (head_late k K i mm op _ t S1 J Exp Cp W6) as (Nm & M1 & Eo & Hh & Cap & Lo & Hi & Ok).
 replace (mm+3) with (t+2) in Lo,Hi by lia.
 pose proof (plan_length k (tailOffsetO o m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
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
 destruct (fall_stepE k _ K F a t mm (L6K k) R R2 _ _ _ _ _ _ c A ltac:(lia) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by lia;exact Lo) ltac:(replace (mm+3) with (t+2) by lia;exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by lia;exact Dr) ltac:(replace (mm+3) with (t+2) by lia;exact Fl) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by lia. replace (mm+1) with t in I1 by lia.
 replace (S (S a)) with (a+2) in I1 by lia.
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;lia).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:(lia) ltac:(lia) ltac:(rewrite Ei;unfold expOK in *;lia)
   ltac:(rewrite Ei;replace t with (mm+1) by lia;exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by lia.
 assert (Ser:seriesL k t (tailSeedO o m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffsetO o m) (tailSeedO o m) v t B D ltac:(fold mm;lia)) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by lia.
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;lia) Cp ltac:(replace t with (mm+1) by lia;exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by lia. exact Q. }
 assert (Uv:u1=v) by (clear - L L1;lia).
 assert (Ms:plan k (tailOffsetO o m) (u1-1)=ms).
 { rewrite Uv. rewrite <-(lin3ya9_plan.plan_tail k (tailOffsetO o m) (v-1)). replace (S (v-1)) with v by (clear - U1 Uv;lia). rewrite Pl. reflexivity. }
 split;[|split;[fold m;fold u1;lia|unfold finalPlanO;fold m k u1;rewrite Ms,Ei;exact Ser]].
 unfold tailAtO. cbv zeta. fold m k. fold u1. rewrite Ms,trlG_six.
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by lia. rewrite Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2+2*u1) in End by lia. subst rest.
 replace (a+2*S (length ms)) with (a+2+2*u1) in End by lia. exact End.
Qed.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Theorem four_fallO o mm bs Lf g n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in let t:=S (S d) in let T:=tokJ ka (j+6) (t+2) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (60*Yq ka (j+6) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+6) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists dst cr w,c -[tm]->+ dst /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr))) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+6) (t+2).
Proof.
 intros ka k j d h a t T K7 Pr Test Lo Mb Win Bs. pose proof Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 destruct (lin3ya9_site.four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A4 & X & Ej & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A4,X,Ej,Fn,Gs. fold h in Sl,I1,A4,X,Ej,Fn. fold a in A4,X,Ej,Fn. fold t in Sl.
 assert (K:3<=ka) by (clear - K7;lia). pose proof (four_valid _ _ _ Lg) as V. unfold largeExp in Lg.
 set (w:=lin3e222_pair.produced ka j d) in *.
 assert (Tt:1<=t) by (unfold t;clear;lia).
 assert (V1:valOKh ka (i0K ka+(a-2)) (t+1)) by (rewrite Ej;unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 destruct (placed_trailO o n h t w (lin3e96_ind.Lres (S n) Fb) (lin3f01_enter.olderRuns ka cr Rr) mid (pairBase ka o k+10) I1 F Fn Tt V1 Sl) as (_ & Start).
 fold ka a in Start. rewrite lin3f12_gap.six_gap in Start.
 assert (Ex2:expOK (j+6) (t+2)) by (unfold expOK,t;lia).
 assert (Ex:expOK (i0K ka+(a-2)) (2+t)) by (rewrite Ej;unfold expOK in *;lia).
 pose proof Test as (_ & _ & _ & Bad).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Y4:forall y,(0<=lin3e134_tok.expZ (j+4) y)%Z -> Yq ka (j+6) y=(256*Yq ka (j+4) y)%Z).
 { intros y Hy. replace (j+6) with (j+4+2) by lia. rewrite (lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;lia). lia. }
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka (i0K ka+(a-2)) t K);[|exact Ex|].
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. unfold t. apply V. lia.
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. exact Bad. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as B1.
 assert (Cp:(capK ka<=tokJ ka (i0K ka+(a-2)+2) (t+1))%Z).
 { rewrite Ej. replace (j+4+2) with (j+6) by lia.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (2+t) with (S (1+t)) in Lo by lia. replace (t+1) with (1+t) by lia.
   pose proof (Y4 (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as Y5. rewrite Ej in Price. replace (S (1+t)) with (2+t) in * by lia. lia. }
 assert (Wn:lin3xw6_chain.headOK ka (tokJ ka (i0K ka+(a-2)+2) (t+2)) (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) by (rewrite Ej;replace (j+4+2) with (j+6) by lia;exact (Win Ex2)).
 assert (N:2*S h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 destruct (finish_cross_fallO o _ bs Lf g n (lin3e96_ind.Lres (S n) Fb) h a t _ (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr)) mid K7 A4 Tt X N Ex Price Cp
   Wn (lin3xw6_site.train_firstN ka (S mm) w _ Mb) Start) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. replace (i0K ka+(a-2)+2) with (j+6) in End by lia. fold T in End.
 exists dst,cr,w. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|]. split;[exact RP|]. split;[exact RN|]. split;[exact Gs|]. split;[exact End|]. split;[exact Tu|]. split;[exact Ser|].
 split;[exact A4|]. split;[exact X|]. split;[exact N|exact Ex2].
Qed.
