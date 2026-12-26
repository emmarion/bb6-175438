(* lin3ya4_zero, by hand (stage lin3ya4): ROW TWO UNPAID AT DATE 0 MOD 4 (SZero) ON THE CHILD, as a part of the product over the base lin3ya0.
   Row two's call comes one call later there, so root First at C = 3 mod 4 and row two are ONE part, and the stop is asked for over the other bottom (lin3xq3_bottom.siteLawB / childStopB): zeroStop, an ARGUMENT.  wideZ : the wide stop, the only one with that law so far.
   Rows: cut rows and ties with row three's mark (lin3xq3_rows.thirdUp), what lin3ya0_z_xq3_reg.zero_kid_step takes;  tall and odd rows: its front chain (lin3xs6_z_xq3_chain.front_kid) would have to take KidRows.
   old_kidS : lin3exv_reg.kidS (1024 bits) is contained.   No level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3w48_fast lin3e221_loop lin3e699_guard lin3e35_kap lin3y03_num lin3ya0_z_y03_num lin3w48_fast lin3ya0_z_w48_fast lin3y03_level lin3ya0_z_y03_level lin3y03_gap lin3ya0_z_y03_gap lin3xe2_num lin3xs4_reg.
From L3 Require lin3exv_num lin3exv_two2 lin3exv_reg lin3ya3_z_exv_num lin3ya8_z_exv_reg lin3ya8_z_exv_two2 lin3ya0_z_xq3_reg lin3xq3_bottom lin3xs6_z_xq3_bottom lin3xq3_rows lin3xi2_reg lin3f18_sweep lin3e695_law lin3w48_c_w14_facts lin3w48_c_w37_level lin3ya0_z_y03_gap lin3y03_gap lin3ex4_kid lin3y03_kid lin3e35_kap lin3b2_rle lin3e786_test lin3ya3_swap lin3ya0_eq0 lin3ya0_eq1 lin3ya0_old lin3y03_level lin3ya0_z_w48_fast lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3ya0_width lin3xs4_kid lin3xs4_over lin3xh0_reg lin3e83_law lin3e671_law lin3e787_stop lin3exk_law lin3exk_levels lin3xe4_stop lin3xe4_law lin3xu3_back lin3xu3_kid lin3xu6_exit lin3xu6_reg lin3xu6_branch lin3e668_law lin3ya8_z_xs4_kid lin3e699_pin lin3xu6_stop lin3xm8_stop lin3xp1_stop lin3xp1_site lin3e700_space lin3e705_end lin3x04_stop lin3xv2_kid
 lin3ya0_z_xp1_reg lin3ya0_z_xm8_reg lin3ya8_z_xu3_kid lin3ya8_z_xu5_kid lin3ya8_z_xu6_kid lin3ya4_short lin3ya4_rows lin3ya4_prop lin3v05_end lin3i22_rear lin3e690_price.
From L3 Require Import lin3ya0_free lin3ya4_prod.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Definition StopZ n hh cb : Prop := lin3xs4_kid.sizes n hh cb /\ exists TD,lin3xq3_bottom.siteLawB n TD /\ lin3xs6_z_xq3_bottom.childStopB n TD hh cb.
Definition zeroStop : Type := nat->stopKind->Z->bool.
Definition zeroSound (st:zeroStop) : Prop := forall n z,let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3e695_law.rootFirst k (rootDate k) -> lin3f18_sweep.seedGap k -> forall s Q,st k s Q=true -> exists hh cb,StopZ n hh cb.
Definition plainRow (p:Z*rkind) : bool := match snd p with Norm => true | _ => false end.
Definition zeroG (st:zeroStop) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& Nat.eqb (k mod 4) 0 &&& st k (pS t) (pQ t) &&& lin3ex4_kid.isFirst (pR t) &&& rootT k (pR t) (pC t) &&& gapT k (pC t) &&& (pC t mod 4=?3)%Z &&& (U2+4<=?F)%Z &&&
 (match snd (pTwo t) with SZero => true | _ => false end) &&& lin3ya3_z_exv_num.zeroRowS k U2 (F+1)%Z X &&& lin3ya8_z_exv_two2.under2T k 0 U2 (U2/2)%Z X &&& List.forallb plainRow (pRows t) &&&
 (match List.map fst (pRows t) with U3::U4::us => let vs:=us++tiesFrom (z-length us) (List.last (U4::us) 0%Z) in frontT U4 vs z &&& lin3ya0_z_w48_fast.restF k z X U2 U3 U4 vs &&& lin3w48_c_w14_facts.childT k U4 vs z | _ => false end).
Theorem zero_step st : zeroSound st -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> zeroG st n0 z t=true -> lineStep (S n0) z src.
Proof.
 intros Ss n0 z t src Start Nx H. unfold zeroG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 13 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). destruct (List.map fst (pRows t)) as [|U3 [|U4 us]];try discriminate R. cbv zeta in R. set (vs:=us++tiesFrom (z-length us) (List.last (U4::us) 0%Z)) in *.
 do 2 (apply both in R;let B:=fresh "B" in destruct R as (R & B)).
 apply Nat.eqb_eq in H,R10. apply Nat.leb_le in R11. apply Z.eqb_eq in R5. apply Z.leb_le in R4.
 assert (K:7<=k) by (clear - H;lia). destruct (sizes_k (S n0) z H) as (C12 & _ & Cq & _). fold k in C12,Cq.
 destruct (root_ok k _ _ K R7) as (V & P & RP).
 assert (First:lin3e695_law.rootFirst k (rootDate k)) by (unfold rootP in RP;cbv zeta in RP;destruct (pR t);try discriminate R8;exact RP).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - V C12;lia) V) as EF.
 pose proof (gap_ok k (pC t) K P V R6) as Sg. destruct (Ss (S n0) z H R10 P First Sg _ _ R9) as (hh & cb & (C0 & Hh) & TD & Law & Stop).
 apply front_ok in R. rewrite rest_eq in B0.
 destruct (lin3ya3_z_exv_num.zero_facts_short k _ _ _ K EX EF R2) as (E2 & Zt & _ & Ch).
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 pose proof (lin3ya8_z_exv_reg.third_upS k z _ _ _ _ _ K H EX E2 B0 (lin3ya8_z_exv_two2.saved_by_price k _ _ K EX E2 (proj1 Zt) ltac:(pose proof (proj1 (proj2 (proj2 Zt))) as Bg;clear - Bg;lia) R1)) as Tu.
 assert (M3:rootDate k mod 4=3) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact R5).
 refine (lin3ya0_z_xq3_reg.zero_kid_step n0 z src TD hh cb _ _ _ _ _ H R10 R11 (Z.le_refl _) C0 Hh EX E2 Zt Tp B0 B R _ Tu First C12 M3 _ Law Stop Start Nx).
 - fold k. clear - R4 E2 EF. lia.
 - fold k. clear - Cq. lia.
Qed.
Definition wideZ : zeroStop := fun k s Q => match s with Wide => stopT k Wide Q | _ => false end.
Theorem wide_zero : zeroSound wideZ.
Proof.
 intros n z k Kz K4 Pk First Sg s Q H. unfold wideZ in H. destruct s;try discriminate H. assert (K:7<=k) by (clear - Kz;lia). destruct (stop_ok k Wide Q K H) as (_ & SP). cbn [stopP] in SP. cbv zeta in SP.
 destruct (lin3w48_c_w37_level.wide_sides n z Kz Pk SP) as (Rm & U4 & Ln).
 do 2 eexists. split;[exact (lin3xs4_kid.sizes_of n Wide K)|]. exists (lin3xq3_bottom.wideTailB n).
 exact (conj (lin3xq3_bottom.wide_child_siteB n z Kz K4 SP Rm Ln First Sg) (lin3xs6_z_xq3_bottom.wide_child_stopB n z Kz K4 SP Rm U4 Ln First Sg)).
Qed.
Definition zeroAny (st:zeroStop) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool := match t with lin3xh0_reg.Reg r => zeroG st n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => zeroG st n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem zeroAny_kid st : zeroSound st -> kidSoundF (zeroAny st).
Proof. intro Ss. apply kid_seam. intros n0 z t src St En T _. destruct t as [r|r|r];cbn [zeroAny] in T;[|discriminate T|];exact (zero_step st Ss n0 z _ src St En T). Qed.
Lemma zero_route st n0 z t : zeroG st n0 z t=true -> level (S n0) mod 4=0.
Proof. intro H. unfold zeroG in H. cbv zeta in H. do 11 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj1 (Nat.eqb_eq _ _) (proj2 H)). Qed.
Theorem zeroAny_reg st : regSoundF (zeroAny st).
Proof. intros n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [zeroAny] in T;[|discriminate T|];exact (M (zero_route st n0 z _ T)). Qed.
Lemma plain_rows us : List.forallb plainRow (List.map (fun U=>(U,Norm)) us)=true /\ List.map fst (List.map (fun U=>(U,Norm)) us)=us.
Proof. induction us as [|U us (A & B)];[split;reflexivity|]. cbn [List.map List.forallb plainRow snd fst]. split;[exact A|exact (f_equal (cons U) B)]. Qed.
Theorem kidS_in n0 z r : lin3ya8_z_exv_reg.kidS n0 z r=true -> zeroG wideZ n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intro H. unfold lin3ya8_z_exv_reg.kidS in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 14 (apply both in H;let A:=fresh "R" in destruct H as (H & A)).
 unfold sizeT in R7. do 7 (apply both in R7;let A:=fresh "A" in destruct R7 as (R7 & A)).
 assert (M0:(row 0 r mod 4=?0)%Z=true) by (unfold lin3ya3_z_exv_num.zeroRowS in R2;repeat rewrite Bool.andb_true_iff in R2;tauto).
 unfold zeroG. cbv zeta. fold k. unfold lin3xs4_over.prodOf,lin3xs4_over.secK. cbn [pS pR pQ pC pTwo pRows fst snd]. destruct (gW r) eqn:Ew;try discriminate R10. rewrite M0. cbn [lin3xs4_over.thirdK].
 unfold lin3xi2_reg.rootZ in R11. assert (Fi:lin3ex4_kid.isFirst (gR r)=true) by (destruct (gR r);try discriminate R11;reflexivity).
 destruct (gS r) eqn:Es;try discriminate R12. cbn [wideZ]. unfold callZ in R8,R2. rewrite R7,A5,H,R6,Fi,R5,R4,R9,R8,R2,R1.
 unfold row,above in *. destruct (gCut r) as [|U2 [|U3 [|U4 us]]];try discriminate A0. cbn [List.nth List.skipn List.tl List.map fst snd List.forallb plainRow] in *.
 destruct (plain_rows us) as (Pa & Pb). rewrite Pa,Pb. change (List.last (U2::U3::U4::us) 0%Z) with (List.last (U4::us) 0%Z) in R0,R,R3. rewrite R3,R0. exact R.
Qed.
End WidthS.
Section Old.
Local Existing Instance lin3ya0_width.w1024.
Theorem old_kidS n0 z r : lin3exv_reg.kidS n0 z r=true -> zeroG wideZ n0 z (lin3xs4_over.prodOf r)=true.
Proof.
 intro H. apply kidS_in. unfold lin3exv_reg.kidS in H. cbv zeta in H. unfold lin3ya8_z_exv_reg.kidS. cbv zeta. set (k:=level (S n0)) in *.
 do 14 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). pose proof (lin3ya0_old.size3 n0 z r R7) as (Ba & Bb).
 rewrite H,R12,R11,R10,R9,R8. rewrite lin3ya0_eq1.s_y03_level_sizeT by assumption. fold k. rewrite R7. lin3ya3_swap.sw0. rewrite R6,R5,R4,R3.
 assert (Z2:lin3ya3_z_exv_num.zeroRowS k (row 0 r) (callZ r+1)%Z (scaleT k)=true) by (unfold lin3ya3_z_exv_num.zeroRowS;lin3ya3_swap.sw0;exact R2). rewrite Z2.
 assert (U2:lin3ya8_z_exv_two2.under2T k 0 (row 0 r) (row 0 r/2)%Z (scaleT k)=true) by (unfold lin3ya8_z_exv_two2.under2T;lin3ya3_swap.sw0;exact R1). rewrite U2,lin3ya0_eq1.s_w48_fast_restF by assumption. rewrite R0. exact R.
Qed.
End Old.
