(* lin3xs6_z_y04_level: lin3y04_level WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3y04_level. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e668_law lin3e671_law lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3v05_end lin3w11_tests lin3w12_level lin3xs6_z_w12_level lin3w13_fold lin3xs6_z_w13_fold lin3w16_fold lin3xs6_z_w16_fold lin3w16_merge lin3xs6_z_w16_merge lin3w17_rest lin3xs6_z_w17_rest lin3w17_step lin3xs6_z_w17_step lin3w17_two lin3w18_low lin3xs6_z_w18_low lin3w18_pinch lin3xs6_z_w18_pinch lin3w18_two lin3w20_fold lin3xs6_z_w20_fold lin3w20_pinch30 lin3xs6_z_w20_pinch30 lin3w23_pinch1 lin3xs6_z_w23_pinch1 lin3w24_fold lin3xs6_z_w24_fold lin3w24_two lin3w25_fold lin3xs6_z_w25_fold lin3w26_pinch lin3xs6_z_w26_pinch lin3w27_pinch lin3xs6_z_w27_pinch lin3w29_pinch lin3xs6_z_w29_pinch lin3w31_pinch lin3xs6_z_w31_pinch lin3w32_fold1 lin3xs6_z_w32_fold1 lin3w32_wide lin3xs6_z_w32_wide lin3w35_fold lin3xs6_z_w35_fold lin3w36_test lin3xs6_z_w36_test lin3w38_pinch lin3xs6_z_w38_pinch lin3w40_pinch lin3xs6_z_w40_pinch lin3w42_pinch lin3xs6_z_w42_pinch lin3w43_level lin3xs6_z_w43_level lin3w58_rest lin3w60_step lin3xs6_z_w60_step lin3y04_switch lin3z01_tie lin3xs6_z_z01_tie lin3z01_wide lin3xs6_z_z01_wide.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y04_num lin3w57_fast lin3xs6_z_w57_fast.
From L3 Require Import lin3y04_level.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation levelT := lin3xs6_z_w12_level.levelT.
Local Notation restT := lin3xs6_z_w17_rest.restT.
Local Notation cutT := lin3w12_level.cutT.
Local Notation oddT := lin3w18_low.oddT.
Local Notation lowT := lin3w17_step.lowT.
Local Notation paidT := lin3w24_two.paidT.
Definition sizeT (k z:nat) (r:RegLevel) : bool :=
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (Z.of_nat z+16<=?Z.of_nat z+16)%Z &&& (2*(8*Z.of_nat k+64)<=?gC r)%Z &&& (gC r+3<=?gQ r)%Z &&& (gQ r<=?2*gC r)%Z &&&
 Nat.leb 3 (length (gCut r)) &&& chainT (callZ r) (gCut r).
Definition rowsT (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 frontKT z r &&& match gW r with
 | Paid => levelF k z X F U2 U3 U4 us
 | Tight => (2*(8*Z.of_nat k+64)<=?U2)%Z &&& paidF k X F U2 &&& restF k z X U2 U3 U4 us
 | Odd2 => oddF k X F U2 &&& restF k z X U2 U3 U4 us
 | Low2 => lowF k X F U2 &&& restF k z X U2 U3 U4 us
 | Odd3 => cutE (direct k X 0) U2 (F+1)%Z X &&& restUF k z X U2 U3 U4 us
 | Tie4 => tieF k z X F U2 U3 U4 us end.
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
 | Odd3 => cutT k 0 U2 (F+1)%Z X=true /\ lin3xs6_z_w36_test.restU k z X U2 U3 U4 us=true
 | Tie4 => lin3xs6_z_z01_tie.tieT k z X F U2 U3 U4 us=true end.
Lemma reg_parts : commonT n0 z r=true ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=Z.of_nat z+16)%Z) /\ (Z.of_nat C=gC r /\ Z.of_nat q=gQ r /\ C+3<=q /\ 2*(8*k+64)<=C) /\ (64<=pK k)%Z /\ stopP k (gS r) /\ rootP k (gR r) /\
 pK k=X /\ Z.of_nat (finalK k)=F /\ rowsP /\ frontK z r=F1.
Proof.
 intro H. unfold commonT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|split;[clear - V VQ A2;lia|clear - V A3;lia]]]|]. split;[exact P|]. split;[exact SP|]. split;[exact RP|].
 split;[exact (scale_ok k)|]. split;[exact (final_ok k (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (frontK_ok _ _ Fr)].
 unfold rowsP. destruct (gW r);[|apply both in Rw;destruct Rw as (Rw & R2);apply both in Rw;destruct Rw as (R0 & R1);rewrite paid_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite odd_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite low_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite cut_e in R1|].
 - rewrite <-level_eq. exact Rw.
 - rewrite <-rest_eq. apply Z.leb_le in R0. exact (conj R1 (conj R2 R0)).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-restU_eq. exact (conj R1 R2).
 - rewrite <-tie_eq. exact Rw.
Qed.
End Reg.
Definition regT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in routeT anyT anyT k r &&& commonT n0 z r &&& routeT (extraT k) (switchR (S (S n0)) k) k r.
Local Notation stepTo n0 z src := (exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst).
Lemma cap_ok z : (Z.of_nat z+16<=Z.of_nat z+16)%Z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z. Proof. clear. lia. Qed.
Theorem pinch_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src ->
 level (S n0) mod 4=2 -> pinchT (extraT (level (S n0))) (switchR (S (S n0)) (level (S n0))) r=true -> commonT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx M B T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold pinchT in B. unfold rowsP in Rw. unfold frontK in Fl. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [stopP rootP] in SP,RP;cbv zeta in SP,RP.
 - exact (lin3xs6_z_w23_pinch1.pinch_one_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w40_pinch.pinch_one_tight_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw)) Fl Start Nx).
 - exact (lin3xs6_z_w38_pinch.pinch_one_low_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj2 Rw) Fl Start Nx).
 - exact (lin3xs6_z_w20_pinch30.pinch_two_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w42_pinch.pinch_three_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w26_pinch.pinch_three_lean_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj1 (proj2 SP)) (proj2 (proj2 SP)) P RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w27_pinch.pinch_four_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w29_pinch.pinch_four_empty_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w31_pinch.pinch_merge_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w18_pinch.pinch_step_low n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP (or_introl RP) Cq Big EX EF (proj1 Rw) (proj2 Rw) Fl Start Nx).
 - exact (lin3xs6_z_z01_wide.pinch_wide_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP RP (even_date _ r V B) Big P EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w32_wide.occ_wide_level n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_introl RP) P EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w32_wide.occ_wide_level n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_intror RP) P EX EF Rw Ex Fl Start Nx).
 - assert (K:7<=level (S n0)) by (clear - Kz;lia). destruct (lin3y04_switch.switch_ok _ _ _ K P VQ B) as (Mk & Od).
   exact (lin3xs6_z_w60_step.pinch_switch_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (lin3w58_rest.tight_stop _ _ SP) (lin3y04_switch.tight_switch _ K SP) (lin3w58_rest.tight_at (S n0) _ K SP) Od Mk RP Cq Big EX EF Rw Fl Start Nx).
Qed.
Theorem fold_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src ->
 level (S n0) mod 4=3 -> foldT (extraT (level (S n0))) r=true -> commonT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx M B T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold foldT in B. unfold rowsP in Rw. unfold frontK in Fl. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [stopP rootP] in SP,RP;cbv zeta in SP,RP.
 - exact (lin3xs6_z_w32_fold1.fold_one_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb P (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w20_fold.fold_two_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w35_fold.fold_two_tight_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw)) Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w16_fold.occ_fold_two_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) C3 RP EX EF Rw Ex Fl Start Nx).
 - exact (lin3xs6_z_w24_fold.fold_four_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) P RP Cq Big EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w25_fold.fold_merge_first_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP RP Cq Big EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w16_merge.occ_fold_merge_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_introl RP) EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w16_merge.occ_fold_merge_step n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP C3 (or_intror RP) EX EF Rw Ex Fl Start Nx).
 - exact (lin3xs6_z_w43_level.occ_fold_merge_high n0 z false src _ _ _ _ _ _ Kz M Z1 Zb SP (mod_date _ r 1 V B) RP EX EF Rw Fl Start Nx).
 - exact (lin3xs6_z_w25_fold.fold_merge_first_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) RP Cq Big EX EF Rw Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w16_merge.occ_fold_merge_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) C3 (or_introl RP) EX EF Rw Ex Fl Start Nx).
 - destruct (extra_ok _ r V B) as (C3 & Ex). exact (lin3xs6_z_w16_merge.occ_fold_merge_step n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) C3 (or_intror RP) EX EF Rw Ex Fl Start Nx).
 - exact (lin3xs6_z_w43_level.occ_fold_merge_high n0 z true src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (mod_date _ r 1 V B) RP EX EF Rw Fl Start Nx).
 - rewrite EX in P. exact (lin3xs6_z_w13_fold.fold_empty_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb SP RP (mod_date _ r 2 V B) EX P EF Rw Fl Start Nx).
Qed.
Theorem reg_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> regT n0 z r=true -> stepTo n0 z src.
Proof.
 intros Start Nx H. unfold regT in H. cbv zeta in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (_ & T). unfold routeT,modT in B.
 destruct (Nat.eqb (level (S n0) mod 4) 2) eqn:M;[apply Nat.eqb_eq in M;exact (pinch_level n0 z r src Start Nx M B T)|].
 destruct (Nat.eqb (level (S n0) mod 4) 3) eqn:M3;[apply Nat.eqb_eq in M3;exact (fold_level n0 z r src Start Nx M3 B T)|discriminate].
Qed.
