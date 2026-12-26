From BusyCoq Require BB62 TM.
From L3 Require lin3xs4_reg lin3xs4_four lin3exv_num lin3xs4_product lin3x05_cross lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3xs4_reg.
(* lin3xu1_four (work/lin3xu1/gen_four.py): THE PRODUCT CHECKER WITHOUT A TEST ON THE NEXT ROW'S MARKER 0.  prodLevelM = lin3xs4_reg.prodLevelT with two row parts of lin3xs4_four in place of the tested ones:
   occupied root at C = 3 mod 4 over a paid row two: no cutE at F+2, no goneTwoT;  row two unpaid at 0 mod 4: no threeOK, zeroRowS for zeroRowT.  keep_prod: whatever prodLevelT accepted is accepted. *)
Definition zeroT2M (k z:nat) (X F U2:Z) (rows:list (Z*rkind)) : bool := let l:=List.map fst rows in let U3:=List.nth 0 l 0%Z in let U4:=List.nth 1 l 0%Z in
 let us:=List.skipn 2 l++tiesFrom (z-length (List.skipn 2 l)) (List.last l 0%Z) in
 frontT U4 us z &&& lin3exv_num.zeroRowS k U2 (F+1)%Z X &&& restF k z X U2 U3 U4 us.
Definition occThreeM (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool :=
 (C mod 4=?3)%Z &&& (match kd with SPaid => true | _ => false end) &&& (match r with Low | Mid | High => true | _ => false end) &&& rootT k r C &&& secT k X F U SPaid.
Definition occM (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if (C mod 4=?1)%Z then occOne one k X r C F U kd else occThreeM k X r C F U kd.
Definition headM (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if plainR r then rootT k r C &&& secT k X F U kd else occM one k X r C F U kd.
Definition zeroPartM (k z:nat) (X F:Z) (t:ProdLevel) : bool := plainR (pR t) &&& rootT k (pR t) (pC t) &&& zeroT2M k z X F (fst (pTwo t)) (pRows t).
Definition partsM (n0 z:nat) (one:bool) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 match kd with SZero => zeroPartM k z X F t | _ => headM one k X (pR t) (pC t) F U2 kd &&& tailT k z X U2 (secF U2 kd) (pRows t) end.
Definition prodLevelM (n0 z:nat) (t:ProdLevel) : bool := numT (level (S n0)) z t &&&
 let one:=oneStop n0 (pS t) (pQ t) in (if one then true else twoStop n0 (pS t) (pQ t)) &&& partsM n0 z one t.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3xs4_parts.SecondOK.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RestOK := lin3xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
(* KEEP *)
Lemma keep_zeroT2 k z X F U2 rows : zeroT2 k z X F U2 rows=true -> zeroT2M k z X F U2 rows=true.
Proof. intro H. unfold zeroT2 in H. cbv zeta in H. do 3 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). unfold zeroT2M. cbv zeta. rewrite H,R,(lin3exv_num.zero_row_weaker _ _ _ _ R1). reflexivity. Qed.
Lemma keep_occ k X r C F U kd : occThree k X r C F U kd=true -> occThreeM k X r C F U kd=true.
Proof. intro H. unfold occThree in H. apply both in H. exact (proj1 H). Qed.
Theorem keep_parts n0 z one t : partsT n0 z one t=true -> partsM n0 z one t=true.
Proof.
 intro H. unfold partsT,partsM,headT,headM,occT,occM,zeroPart,zeroPartM in *. cbv zeta in *.
 destruct (snd (pTwo t));try (apply both in H;destruct H as (H & Tl);rewrite Tl;destruct (plainR (pR t));[rewrite H;reflexivity|];destruct (pC t mod 4=?1)%Z;[rewrite H;reflexivity|rewrite (keep_occ _ _ _ _ _ _ _ H);reflexivity]).
 apply both in H. destruct H as (H & Z2). rewrite H,(keep_zeroT2 _ _ _ _ _ _ Z2). reflexivity.
Qed.
Theorem keep_prod n0 z t : prodLevelT n0 z t=true -> prodLevelM n0 z t=true.
Proof.
 intro H. unfold prodLevelT in H. cbv zeta in H. apply both in H. destruct H as (N & H). apply both in H. destruct H as (St & Pt). unfold prodLevelM. cbv zeta. rewrite N,St,(keep_parts _ _ _ _ Pt). reflexivity.
Qed.
Section Three.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (scaleT k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
(* the contact of an occupied root under a paid row two is at most 4 of 4^P *)
Lemma occ_contact r Cz : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=3 -> lin3e786_switch.secondToll k=true -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros Pl Ro M Tl. assert (K:7<=k) by (clear - Kz;lia). destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (lin3w23_marker.last_marker k K P64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (_ & X4 & _). exact X4.
Qed.
Theorem sec_free r Cz F U : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> Z.of_nat (finalK k)=F -> C mod 4=3 -> secT k X F U SPaid=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_switch.secondToll k=true /\ SecondLaw n0 (S C) (lin3x05_pass.secondOcc k) /\ SecondOK n0 z lin3f27_link.FE (lin3x05_pass.secondOcc k) (secF U SPaid).
Proof.
 intros Pl Ro EF M T. assert (K:7<=k) by (clear - Kz;lia). pose proof (scale_ok k) as EX. cbn [secT] in T. apply both in T. destruct T as (B & T). rewrite cut_e in T.
 pose proof (second_paid k X F U K EX EF B T) as W. destruct W as (V2 & S2 & _ & _ & _ & W).
 assert (Tl:lin3e786_switch.secondToll k=true).
 { destruct (lin3w48_c_w12_level.cut_facts k 0 (Z.to_nat U) (S (finalK k)) U (F+1)%Z X K EX ltac:(clear - V2;lia) ltac:(clear - EF;lia) T) as (h & Eh & S0 & H1 & _).
   exact (proj1 (proj2 (proj2 (lin3w11_rows.second_cut k h K S0 H1)))). }
 split;[exact V2|]. split;[exact Tl|]. split;[exact (lin3xs4_rows.second_law_three n0 z Kz Z1 S2 Tl)|].
 exact (lin3xs4_four.second_ok_occ n0 z Kz Z1 lin3f27_link.FE X F U ltac:(discriminate) ltac:(clear - Big;lia) M (occ_contact r Cz Pl Ro M Tl) EX EF V2 T B).
Qed.
End Three.
Theorem prod_stepM n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodLevelM n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold prodLevelM,numT,partsM,zeroPartM,headM in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Pt). apply both in Pt. destruct Pt as (St & Pt). do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A2. apply Z.leb_le in A,A0,A1. rename A2 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3xh1_reg.rootW k (pC t)=true).
 { destruct (snd (pTwo t)) eqn:Kd;
   try (apply both in Pt;destruct Pt as (Pt & _);destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|];
     unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z;[apply both in Pt;destruct Pt as (_ & Pt);destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt]
      |apply both in Pt;destruct Pt as (Pt & _);apply both in Pt;destruct Pt as (_ & Pt);exists (pR t);left;exact Pt]).
   apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 assert (VP:Z.of_nat (rootDate k)=pC t /\ (64<=lin3e83_law.pK k)%Z).
 { destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P). }
 clear Dt. destruct VP as (V & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 (* the stop *)
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm /\ (oneStop n0 (pS t) (pQ t)=true -> mm=S (lastTurn k))).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A;lia|exact Big]|]. split;[left;reflexivity|reflexivity].
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|]. split;[right;exact (conj eq_refl Pos)|discriminate]. }
 destruct Sp as (mm & Sk & Vi & Vo).
 pose proof (cap_ok z A1) as Zb.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
   unfold zeroT2M in Rw. cbv zeta in Rw. do 2 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R0.
   destruct (lin3exv_num.zero_facts_short k _ _ _ K EX EF R1) as (E2 & Zt & _ & Ch).
   pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
   exact (lin3xs4_product.product_level n0 z mm R _ Kz Sk (Rk mm Vi) (lin3xs4_tails.zero_entry n0 z Kz R _ _ _ _ _ EX E2 Zt Tp R0 Z1 Zb Lb)
     (lin3xs4_four.zero_rows_free n0 z Kz Z1 (lin3xs4_product.rF R) _ _ _ _ _ EX E2 Zt R0 Rw) src Start Nx). }
 all:apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk);
   destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S2 (So _) T1 T2 src Start Nx)|].
 all:unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [pose proof (mod_nat k (pC t) 1 V M1) as M;apply both in Pt;destruct Pt as (Se & Ro);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   pose proof (lin3xs4_rows.second_law_one n0 w2 (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3;
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S3 (So _) T1 T2 src Start Nx)
   |apply both in Ro;destruct Ro as (Ro & Rw);apply both in Ro;destruct Ro as (On & _);rewrite (Vo On) in Sk;
    destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb _ R _ w2 _ _ Sk (fun _=>Rk) La S3 (So _) T1 T2 src Start Nx)]|].
 all:do 4 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B2.
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 destruct (sec_free n0 z Kz Z1 P64 Big _ _ _ _ B1 B0 EF M B) as (E2 & Tw & S2 & So). destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B1 B0 M Tw) as (R & La & Ef & Rk).
 rewrite <-Ef in So.
 exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ _ _ _ Sk (Rk mm) La S2 So T1 T2 src Start Nx).
Qed.
