From BusyCoq Require BB62 TM.
From L3 Require lin3e668_law lin3e671_law lin3e83_law lin3ex7_c_w11_tests lin3ex7_c_w12_level lin3ex7_c_w16_fold lin3ex7_c_w16_merge lin3ex7_c_w17_rest lin3ex7_c_w17_step lin3ex7_c_w17_two lin3ex7_c_w18_low lin3ex7_c_w18_pinch lin3ex7_c_w18_two lin3ex7_c_w20_fold lin3ex7_c_w20_pinch30 lin3ex7_c_w23_pinch1 lin3ex7_c_w24_fold lin3ex7_c_w24_two lin3ex7_c_w25_fold lin3ex7_c_w26_pinch lin3ex7_c_w27_pinch lin3ex7_c_w29_pinch lin3ex7_c_w31_pinch lin3ex7_c_w32_fold1 lin3ex7_c_w32_wide lin3ex7_c_w35_fold lin3ex7_c_w36_test lin3ex7_c_w38_pinch lin3ex7_c_w40_pinch lin3ex7_c_w42_pinch lin3ex7_c_w43_level lin3ex7_c_w54_wfast lin3ex7_c_w54_wlevel lin3ex7_c_z01_wide lin3ex7_pow lin3f27_link lin3i22_rear lin3v05_end lin3y03_level.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard.
Notation rowKind := lin3y03_level.rowKind.
Notation Paid := lin3y03_level.Paid.
Notation Tight := lin3y03_level.Tight.
Notation Odd2 := lin3y03_level.Odd2.
Notation Low2 := lin3y03_level.Low2.
Notation Even3 := lin3y03_level.Even3.
Notation Odd3 := lin3y03_level.Odd3.
Notation RegLevel := lin3y03_level.RegLevel.
Notation Build_RegLevel := lin3y03_level.Build_RegLevel.
Notation gS := lin3y03_level.gS.
Notation gR := lin3y03_level.gR.
Notation gW := lin3y03_level.gW.
Notation gQ := lin3y03_level.gQ.
Notation gC := lin3y03_level.gC.
Notation gCut := lin3y03_level.gCut.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation restT := lin3ex7_c_w17_rest.restT.
Local Notation cutT := lin3ex7_c_w12_level.cutT.
Local Notation oddT := lin3ex7_c_w18_low.oddT.
Local Notation lowT := lin3ex7_c_w17_step.lowT.
Local Notation paidT := lin3ex7_c_w24_two.paidT.
Fixpoint tiesFrom (n:nat) (U:Z) : list Z := match n with O => nil | S m => let t:=((U-9)/4)%Z in t::tiesFrom m t end.
Definition row (i:nat) (r:RegLevel) : Z := nth i (gCut r) 0%Z.
Definition above (z:nat) (r:RegLevel) : list Z := let us:=skipn 3 (gCut r) in us++tiesFrom (z-length us) (last (gCut r) 0%Z).
Definition callZ (r:RegLevel) : Z := ((gC r-12)/4)%Z.
Fixpoint chainT (M:Z) (l:list Z) : bool := match l with nil => true | U::l' => (9<=?U)%Z &&& (U<=?M)%Z &&& chainT ((U-9)/4)%Z l' end.
Definition frontT (U4:Z) us z : bool := match lin3ex7_c_w12_level.fronts U4 us z with F1 => true | _ => false end.
Lemma front_ok U4 us z : frontT U4 us z=true -> lin3ex7_c_w12_level.fronts U4 us z=F1.
Proof. unfold frontT. destruct (lin3ex7_c_w12_level.fronts U4 us z);try discriminate. reflexivity. Qed.
Definition paidF k (X F U2:Z) : bool := let e:=direct k X 0 in (9<=?U2)%Z &&& (U2+4<=?F)%Z &&& safeE e (U2-1) X &&& tollE e U2 (U2/2) X &&& zeroE e F X.
Definition oddF k (X F U2:Z) : bool := let e:=direct k X 0 in (U2 mod 2=?1)%Z &&& (U2+1<=?F)%Z &&& (2*(8*Z.of_nat k+64)<=?U2)%Z &&& safeE e (U2-1) X &&& over3E e U2 (U2/2) X &&& underE e U2 (U2/2) X
 &&& highE e (U2+1) ((U2+1)/2) X &&& highE e (U2+1) ((U2+1)/2-2) X &&& zeroE e F X.
Definition lowF k (X F U2:Z) : bool := let e:=direct k X 0 in (U2 mod 4=?2)%Z &&& (U2+4<=?F)%Z &&& (2*(8*Z.of_nat k+64)<=?U2)%Z &&& safeE e (U2-1) X &&& overE e U2 (U2/2) X &&& underE e U2 (U2/2) X
 &&& highE e (U2+1) (U2/2) X &&& highE e (U2+1) (U2/2-2) X &&& zeroE e F X.
Lemma paid_eq k X F U2 : paidF k X F U2=paidT k X F U2.
Proof.
 unfold paidF,paidT. cbv zeta. rewrite safe_e,toll_e,zero_e. generalize (9<=?U2)%Z (U2+4<=?F)%Z (lin3ex7_c_w11_tests.safeT k 0 (U2-1) X) (lin3ex7_c_w24_two.tollT k 0 U2 (U2/2) X) (lin3ex7_c_w11_tests.zeroT k 0 F X).
 intros [] [] [] [] [];reflexivity.
Qed.
Lemma odd_eq k X F U2 : oddF k X F U2=oddT k X F U2.
Proof.
 unfold oddF,oddT. cbv zeta. rewrite safe_e,over3_e,under_e,!high_e,zero_e.
 generalize (U2 mod 2=?1)%Z (U2+1<=?F)%Z (2*(8*Z.of_nat k+64)<=?U2)%Z (lin3ex7_c_w11_tests.safeT k 0 (U2-1) X) (lin3ex7_c_w18_two.over3T k 0 U2 (U2/2) X) (lin3ex7_c_w17_two.underT k 0 U2 (U2/2) X)
  (lin3ex7_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2) X) (lin3ex7_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2-2) X) (lin3ex7_c_w11_tests.zeroT k 0 F X).
 intros [] [] [] [] [] [] [] [] [];reflexivity.
Qed.
Lemma low_eq k X F U2 : lowF k X F U2=lowT k X F U2.
Proof.
 unfold lowF,lowT. cbv zeta. rewrite safe_e,over_e,under_e,!high_e,zero_e.
 generalize (U2 mod 4=?2)%Z (U2+4<=?F)%Z (2*(8*Z.of_nat k+64)<=?U2)%Z (lin3ex7_c_w11_tests.safeT k 0 (U2-1) X) (lin3ex7_c_w17_two.overT k 0 U2 (U2/2) X) (lin3ex7_c_w17_two.underT k 0 U2 (U2/2) X)
  (lin3ex7_c_w11_tests.highT k 0 (U2+1) (U2/2) X) (lin3ex7_c_w11_tests.highT k 0 (U2+1) (U2/2-2) X) (lin3ex7_c_w11_tests.zeroT k 0 F X).
 intros [] [] [] [] [] [] [] [] [];reflexivity.
Qed.
Definition sizeT (k z:nat) (r:RegLevel) : bool :=
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (Z.of_nat z+16<=?lin3ex7_pow.wS)%Z &&& (2*(8*Z.of_nat k+64)<=?gC r)%Z &&& (gC r+3<=?gQ r)%Z &&& (gQ r<=?2*gC r)%Z &&&
 Nat.leb 3 (length (gCut r)) &&& chainT (callZ r) (gCut r).
Definition rowsT (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 frontT U4 us z &&& match gW r with
 | Paid => levelF k z X F U2 U3 U4 us
 | Tight => (2*(8*Z.of_nat k+64)<=?U2)%Z &&& paidF k X F U2 &&& restF k z X U2 U3 U4 us
 | Odd2 => oddF k X F U2 &&& restF k z X U2 U3 U4 us
 | Low2 => lowF k X F U2 &&& restF k z X U2 U3 U4 us
 | Even3 => lin3ex7_c_w54_wfast.levelEF k z X F U2 U3 U4 us
 | Odd3 => cutE (direct k X 0) U2 (F+1)%Z X &&& restUF k z X U2 U3 U4 us end.
Definition commonT (n0 z:nat) (r:RegLevel) : bool :=
 let k:=level (S n0) in sizeT k z r &&& stopT k (gS r) (gQ r) &&& rootT k (gR r) (gC r) &&& rowsT k z r.
Section Reg.
Variables (n0 z:nat) (r:RegLevel).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation X := (scaleT k).
Local Notation F := (callZ r).
Local Notation U2 := (row 0 r).
Local Notation U3 := (row 1 r).
Local Notation U4 := (row 2 r).
Local Notation us := (above z r).
Definition rowsP : Prop := match gW r with
 | Paid => levelT k z X F U2 U3 U4 us=true
 | Tight => paidT k X F U2=true /\ restT k z X U2 U3 U4 us=true /\ (2*(8*Z.of_nat k+64)<=U2)%Z
 | Odd2 => oddT k X F U2=true /\ restT k z X U2 U3 U4 us=true
 | Low2 => lowT k X F U2=true /\ restT k z X U2 U3 U4 us=true
 | Even3 => lin3ex7_c_w54_wlevel.levelE k z X F U2 U3 U4 us=true
 | Odd3 => cutT k 0 U2 (F+1)%Z X=true /\ lin3ex7_c_w36_test.restU k z X U2 U3 U4 us=true end.
Lemma reg_parts : commonT n0 z r=true ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=1073741808)%Z) /\ (Z.of_nat C=gC r /\ Z.of_nat q=gQ r /\ C+3<=q /\ 2*(8*k+64)<=C) /\ (64<=pK k)%Z /\ stopP k (gS r) /\ rootP k (gR r) /\
 pK k=X /\ Z.of_nat (finalK k)=F /\ rowsP /\ lin3ex7_c_w12_level.fronts U4 us z=F1.
Proof.
 intro H. unfold commonT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3. apply lin3ex7_pow.cap_le in A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|split;[clear - V VQ A2;lia|clear - V A3;lia]]]|]. split;[exact P|]. split;[exact SP|]. split;[exact RP|].
 split;[exact (scale_ok k)|]. split;[exact (final_ok k (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (front_ok _ _ _ Fr)].
 unfold rowsP. destruct (gW r);[|apply both in Rw;destruct Rw as (Rw & R2);apply both in Rw;destruct Rw as (R0 & R1);rewrite paid_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite odd_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite low_eq in R1| |apply both in Rw;destruct Rw as (R1 & R2);rewrite cut_e in R1].
 - rewrite <-level_eq. exact Rw.
 - rewrite <-rest_eq. apply Z.leb_le in R0. exact (conj R1 (conj R2 R0)).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-lin3ex7_c_w54_wfast.levelE_eq. exact Rw.
 - rewrite <-restU_eq. exact (conj R1 R2).
Qed.
End Reg.
Definition modT (k a:nat) : bool := Nat.eqb (k mod 4) a.
Definition extraT (k:nat) (r:RegLevel) : bool := (gC r mod 4=?3)%Z &&& cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k).
Definition pinchT (ex:RegLevel->bool) (r:RegLevel) : bool := match gS r,gR r,gW r with
 | One,First,(Paid|Tight|Odd2) | Two,First,Paid | (Three|ThreeLean),First,Paid | Four,(First|Void),Paid | Full,First,(Paid|Odd2) => true
 | Wide,First,Paid => Z.even (gC r) | Wide,(Low|Mid),Paid => ex r
 | _,_,_ => false end.
Definition foldT (ex:RegLevel->bool) (r:RegLevel) : bool := match gS r,gR r,gW r with
 | One,First,Paid | Two,First,(Paid|Tight|Even3) | FourLean,First,Paid | (Short|Full),First,Paid => true
 | Two,Low,Paid | (Short|Full),(Low|Mid),Paid => ex r
 | (Short|Full),High,Paid => (gC r mod 4=?1)%Z
 | _,_,_ => false end.
Definition routeT (ex:RegLevel->bool) (k:nat) (r:RegLevel) : bool := if modT k 2 then pinchT ex r else if modT k 3 then foldT ex r else false.
Definition anyT (r:RegLevel) : bool := true.
Definition regT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in routeT anyT k r &&& commonT n0 z r &&& routeT (extraT k) k r.
Local Notation stepTo n0 z src := (exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst).
Lemma mod_date k r a : Z.of_nat (rootDate k)=gC r -> (gC r mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.
Lemma extra_ok k r : Z.of_nat (rootDate k)=gC r -> extraT k r=true -> rootDate k mod 4=3 /\ cutT k 0 (row 0 r) (callZ r+2)%Z (scaleT k)=true.
Proof. intros V H. apply both in H. destruct H as (A & B). rewrite cut_e in B. exact (conj (mod_date k r 3 V A) B). Qed.
Lemma even_date k r : Z.of_nat (rootDate k)=gC r -> Z.even (gC r)=true -> rootDate k mod 2=0.
Proof. intros V H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. change (Z.of_nat 2) with 2%Z. rewrite Zmod_even,H. reflexivity. Qed.
Lemma cap_ok z : (Z.of_nat z+16<=1073741808)%Z -> (Z.of_nat z+16<=1073741824)%Z. Proof. clear. lia. Qed.
Theorem pinch_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src ->
 level (S n0) mod 4=2 -> pinchT (extraT (level (S n0))) r=true -> commonT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx M B T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold pinchT in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [stopP rootP] in SP,RP;cbv zeta in SP,RP.
 - exact (lin3ex7_c_w23_pinch1.pinch_one_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w40_pinch.pinch_one_tight_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw)) Fl Start Nx).
 - exact (lin3ex7_c_w38_pinch.pinch_one_low_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj2 Rw) Fl Start Nx).
 - exact (lin3ex7_c_w20_pinch30.pinch_two_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w42_pinch.pinch_three_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w26_pinch.pinch_three_lean_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj1 (proj2 SP)) (proj2 (proj2 SP)) P RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w27_pinch.pinch_four_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w29_pinch.pinch_four_empty_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w31_pinch.pinch_merge_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w18_pinch.pinch_step_low n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP (or_introl RP) Cq Big EX EF (proj1 Rw) (proj2 Rw) Fl Start Nx).
 - exact (lin3ex7_c_z01_wide.pinch_wide_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP RP (even_date _ r V B) Big P EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w32_wide.occ_wide_level n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_introl RP) P EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w32_wide.occ_wide_level n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_intror RP) P EX EF Rw Ex Fl Start Nx).
Qed.
Theorem fold_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src ->
 level (S n0) mod 4=3 -> foldT (extraT (level (S n0))) r=true -> commonT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx M B T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold foldT in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [stopP rootP] in SP,RP;cbv zeta in SP,RP.
 - exact (lin3ex7_c_w32_fold1.fold_one_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w20_fold.fold_two_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w35_fold.fold_two_tight_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw)) Fl Start Nx).
 - exact (lin3ex7_c_w54_wlevel.fold_two_first_stepE n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w16_fold.occ_fold_two_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) C3 RP EX EF Rw Ex Fl Start Nx).
 - exact (lin3ex7_c_w24_fold.fold_four_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) P RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w25_fold.fold_merge_first_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP RP Cq Big EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w16_merge.occ_fold_merge_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_introl RP) EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w16_merge.occ_fold_merge_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_intror RP) EX EF Rw Ex Fl Start Nx).
 - exact (lin3ex7_c_w43_level.occ_fold_merge_high n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP (mod_date _ r 1 V B) RP EX EF Rw Fl Start Nx).
 - exact (lin3ex7_c_w25_fold.fold_merge_first_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w16_merge.occ_fold_merge_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) C3 (or_introl RP) EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3ex7_c_w16_merge.occ_fold_merge_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) C3 (or_intror RP) EX EF Rw Ex Fl Start Nx).
 - exact (lin3ex7_c_w43_level.occ_fold_merge_high n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (mod_date _ r 1 V B) RP EX EF Rw Fl Start Nx).
Qed.
Theorem reg_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> regT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx H. unfold regT in H. cbv zeta in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (_ & T). unfold routeT,modT in B.
 destruct (Nat.eqb (level (S n0) mod 4) 2) eqn:M;[apply Nat.eqb_eq in M;exact (pinch_level n0 z r src Start Nx M B T)|].
 destruct (Nat.eqb (level (S n0) mod 4) 3) eqn:M3;[apply Nat.eqb_eq in M3;exact (fold_level n0 z r src Start Nx M3 B T)|discriminate].
Qed.
End WidthS.
