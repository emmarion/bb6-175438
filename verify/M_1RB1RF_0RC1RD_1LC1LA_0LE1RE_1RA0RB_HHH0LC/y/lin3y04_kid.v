From BusyCoq Require BB62 TM.
From L3 Require lin3e227_upper lin3e257_measured lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e668_law lin3e671_law lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3f27_fold lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_cap lin3v22_step lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w12_level lin3w14_dec lin3w14_facts lin3w17_step lin3w20_child lin3w23_child lin3w24_step lin3w26_child lin3w27_child lin3w28_child lin3w29_child lin3w30_child lin3w32_child lin3w36_dec lin3w36_level lin3w36_test lin3w37_chain lin3w37_level lin3w39_tight lin3w40_child lin3w41_level lin3w44_tight lin3x16_rest lin3x32_frame lin3z01_level lin3z01_tie.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y04_num lin3y04_gap lin3y04_level lin3w57_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation childT := lin3w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Definition hhOf (s:stopKind) (q:nat) : nat := match s with Two => 19+4*q | Three | ThreeLean | Full | Short => 20+4*q | Four | FourLean => 21+4*q | One | Wide | Lift | Switch => 18+4*q end.
Definition cbOf (s:stopKind) (b:nat) : nat := match s with Two => 2*b+4 | Three | ThreeLean | Full | Short => 3*b+8 | Four | FourLean => 4*b+9 | One | Wide | Lift | Switch => b+4 end.
Definition rcOf (c:nat) (o:rootKind) (P:nat) : nat := match c with 2 => 2*P+6 | 3 => match o with Low => 6*P+18 | _ => 3*P+7 end | _ => 3*P+9 end.
Definition laOf (w:rowKind) : nat->nat := match w with Low2 => lin3v23_unpaid.lowaU | _ => lin3v23_rows.lowaS end.
Definition lbOf (c:nat) (o:rootKind) (w:rowKind) : nat->nat := match w with Low2 => lin3v23_unpaid.lowbU | _ =>
 match c with 2 => lin3v23_rows.lowbS | 3 => match o with Low => lin3v23_head.lowbZ | _ => lin3v23_rows.lowbS end | _ => lin3v23_head.lowbZ end end.
Local Notation vK k := (lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k)).
Lemma odd3_rows n z X F U2 U3 U4 us : let k:=level n in k=z+7 -> 7<=k -> (Z.of_nat z<=1000000)%Z -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> (U2+4<=F)%Z ->
 lin3w12_level.cutT k 0 U2 (F+1)%Z X=true /\ lin3w36_test.restU k z X U2 U3 U4 us=true -> childT k U4 us z=true -> lin3w12_level.fronts U4 us z=F1 ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner /\ exists fo ws,lin3w37_chain.childRowsW lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn k) (PK k+4) (21+lin3f27_link.botMg (vK k))%Z (lin3f27_link.botFront lin3f27_link.FE (vK k)) fo (lin3v22_cap.yhiOf n z) ws.
Proof.
 intros k Kz K Zc EX EF Dn (Ct2 & T) Ct Fl. pose proof (proj1 (lin3w37_level.second_only n X F U2 K EX EF Ct2 Dn)) as E2.
 split;[exact (lin3w36_test.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|].
 pose proof (lin3f27_fold.botMg_bound (vK k)) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn k) (PK k+4) Kz ltac:(clear;fold k;lia)) as LF.
 do 2 eexists. exact (lin3w36_dec.child_rows_decL lin3v23_rows.lowaS lin3v23_rows.lowbS n z (18+4*lastTurn k) (PK k+4) (21+lin3f27_link.botMg (vK k))%Z (lin3f27_link.botFront lin3f27_link.FE (vK k)) Kz ltac:(clear - B;lia) LF Zc
  (lin3w36_level.child_decL n z X U2 U3 U4 us Kz K EX E2 T Ct Fl)).
Qed.
Inductive needKind := NoNeed | Gap | OccGap | OccGapX | LiftMark.
Definition needOf (c:nat) (r:RegLevel) : option needKind := match gS r,gR r,gW r,c with
 | Two,(First|FirstOdd),Paid,1 | Two,First,Tight,0 | Four,First,Tight,0 | Four,Extra,Paid,1 | Full,First,Tight,3 | Full,Void,Paid,0 => Some NoNeed
 | Two,First,Paid,3 | Four,First,Tie4,2 | Two,First,Low2,2 | Four,First,Paid,(0|2|3) | Three,First,Paid,(2|3) | One,First,Tight,0 | Wide,First,Paid,(2|3) | Wide,First,Odd3,(2|3) => Some Gap
 | Four,Low,Paid,1 => Some OccGap | Lift,Extra,Paid,3 => Some LiftMark
 | _,_,_,_ => None end.
Definition needT (k:nat) (r:RegLevel) (d:needKind) : bool := match d with
 | NoNeed => true | Gap => gapT k (gC r) | OccGap => ogapT k (gC r) | OccGapX => ogapT k (gC r) &&& cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) | LiftMark => liftT k (gQ r) end.
Definition kidT (n0 z c:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 match needOf c r with None => false | Some d =>
  Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?Z.of_nat c)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& needT k r d end.
Section Kid.
Variables (n0 z c:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (lin3e223_place.upperP k).
Lemma kid_parts : kidT n0 z c r=true -> exists d, needOf c r=Some d /\ k mod 4=0 /\ C mod 4=c /\ C+4<=q /\ (row 0 r+4<=callZ r)%Z /\ commonT n0 z r=true /\ childT k (row 2 r) (above z r) z=true /\ needT k r d=true.
Proof.
 intro H. unfold kidT in H. cbv zeta in H. destruct (needOf c r) as [d|];[|discriminate]. exists d. split;[reflexivity|].
 do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.leb_le in A2,A3.
 destruct (reg_parts n0 z r A1) as (_ & (V & VQ & _) & _). split;[exact H|]. split;[exact (mod_date k r c V A4)|]. split;[clear - V VQ A3;lia|]. exact (conj A2 (conj A1 (conj A0 A))).
Qed.
Ltac opening H := destruct (kid_parts H) as (d & Nd & M & Cm & Cq4 & Dn & T & Ct & Nt);
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl);
 assert (K:7<=k) by (clear - Kz;lia); assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia); assert (C12:12<=C) by (clear - Big;lia);
 pose proof (fun G=>gap_ok k (gC r) K Pk V G) as Gp; pose proof (fun G=>ogap_ok k (gC r) K Pk V G) as Og.
Theorem kid_level : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidT n0 z c r=true ->
 exists dst,src -[tm]->+ dst /\
  childOutR (laOf (gW r)) (lbOf c (gR r) (gW r)) n z (hhOf (gS r) q) (rcOf c (gR r) P) (cbOf (gS r) (PK k)) (resOf n) dst /\
  handOKR (laOf (gW r)) (lbOf c (gR r) (gW r)) n z (hhOf (gS r) q) (rcOf c (gR r) P) (cbOf (gS r) (PK k)).
Proof.
 intros Start Nx H. opening H.
 assert (Tl:gS r=Full -> gR r=First -> (lin3e227_upper.tollL P<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (C/2))%Z).
 { intros _ G. unfold commonT in T. cbv zeta in T. apply both in T. destruct T as (T & _). apply both in T. destruct T as (_ & T). rewrite G in T. exact (first_toll k (gC r) K T). }
 unfold needOf in Nd. unfold rowsP in Rw. unfold frontK in Fl. destruct (gS r) eqn:ES,(gR r) eqn:ER,(gW r) eqn:EW;try discriminate Nd;
 destruct c as [|[|[|[|c']]]];try discriminate Nd;injection Nd as <-;cbn [stopP rootP needT] in SP,RP,Nt;cbv zeta in SP,RP;cbn [laOf lbOf hhOf rcOf cbOf].
 - exact (lin3w26_child.child_level_step_one0 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) Pk RP C12 Cq3 Cm EX EF (proj1 Rw) (proj1 (proj2 Rw)) Ct Fl Start Nx).
 - exact (lin3w14_dec.child_level_step_two n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - destruct (lin3z01_level.child_level_step_two3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx) as (dst & Run & A & B).
   exact (ex_intro _ dst (conj Run (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ A) (lin3x16_rest.hand_std _ _ _ _ _ B)))).
 - exact (lin3w39_tight.child_level_step_twoT0 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) RP C12 Cq3 Cm EX EF (proj1 Rw) (proj1 (proj2 Rw)) Ct Fl Start Nx).
 - exact (lin3w17_step.child_level_step_low n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF (proj1 Rw) (proj2 Rw) Ct Fl Start Nx).
 - exact (lin3w14_dec.child_level_step_two n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w40_child.child_level_step_three2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) Pk RP C12 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w32_child.child_level_step_three3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) Pk RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w29_child.child_level_step_four0 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - destruct (lin3w20_child.child_level_step_four2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx) as (dst & Run & A & B).
   exact (ex_intro _ dst (conj Run (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ A) (lin3x16_rest.hand_std _ _ _ _ _ B)))).
 - destruct (lin3w23_child.child_level_step_four3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx) as (dst & Run & A & B).
   exact (ex_intro _ dst (conj Run (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ A) (lin3x16_rest.hand_std _ _ _ _ _ B)))).
 - exact (lin3w44_tight.child_level_step_fourT0 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) Pk RP C12 Cq3 Cm EX EF (proj1 Rw) (proj1 (proj2 Rw)) Ct Fl Start Nx).
 - destruct (lin3z01_tie.child_tie_four2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx) as (dst & Run & A & B).
   exact (ex_intro _ dst (conj Run (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ A) (lin3x16_rest.hand_std _ _ _ _ _ B)))).
 - exact (lin3w27_child.child_level_step_four_extra n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (proj1 RP) (proj2 RP) C12 Cq4 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w28_child.child_level_step_four_occ n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) RP (Og Nt) Pk C12 Cq4 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w24_step.child_level_step_merge3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (Tl eq_refl eq_refl) C12 Cq3 Cm EX EF (proj1 Rw) (proj1 (proj2 Rw)) Ct Fl Start Nx).
 - exact (lin3w30_child.child_level_step_merge_empty n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) RP C12 Cq4 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w37_level.child_level_step_wide2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc Pk SP (Gp Nt) RP C12 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w37_level.child_level_step_wide3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc Pk SP (Gp Nt) RP C12 Cm Cq3 EX EF Rw Ct Dn Fl Start Nx).
 - destruct (odd3_rows n z _ _ _ _ _ _ Kz K Zc EX EF Dn Rw Ct Fl) as (EP & fo & ws & Rows).
   exact (lin3w37_level.child_step_wide2 n0 z _ _ _ fo ws _ src Kz M Z1 Pk SP (Gp Nt) RP C12 Cm EX EF (proj1 Rw) Dn EP Rows Start Nx).
 - destruct (odd3_rows n z _ _ _ _ _ _ Kz K Zc EX EF Dn Rw Ct Fl) as (EP & fo & ws & Rows).
   exact (lin3w37_level.child_step_wide3 n0 z _ _ _ fo ws _ src Kz M Z1 Pk SP (Gp Nt) RP C12 Cm Cq3 EX EF (proj1 Rw) Dn EP Rows Start Nx).
 - exact (lin3w41_level.child_level_step_full3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc SP (lift_ok k (gQ r) K Pk VQ Nt) (proj1 RP) (proj2 RP) C12 Cm Cq4 EX EF Rw Ct Dn Fl Start Nx).
Qed.
Definition formH : bool := match gS r,gR r,gW r,c with Four,First,Paid,(2|3) | Two,First,Paid,3 | Four,First,Tie4,2 => true | _,_,_,_ => false end.
Theorem kid_levelH : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> formH &&& kidT n0 z c r=true ->
 exists dst,src -[tm]->+ dst /\ lin3v19_hstep.childOutH n z (hhOf (gS r) q) (rcOf c (gR r) P) (cbOf (gS r) (PK k)) (resOf n) dst /\ lin3v22_step.handOK n z (hhOf (gS r) q) (rcOf c (gR r) P) (cbOf (gS r) (PK k)).
Proof.
 intros Start Nx H0. apply both in H0. destruct H0 as (Fh & H). opening H.
 unfold formH in Fh. unfold needOf in Nd. unfold rowsP in Rw. unfold frontK in Fl. destruct (gS r),(gR r),(gW r);try discriminate Fh;
 destruct c as [|[|[|[|c']]]];try discriminate Fh;injection Nd as <-;cbn [stopP rootP needT] in SP,RP,Nt;cbv zeta in SP,RP;cbn [hhOf rcOf cbOf].
 - exact (lin3z01_level.child_level_step_two3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w20_child.child_level_step_four2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3w23_child.child_level_step_four3 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
 - exact (lin3z01_tie.child_tie_four2 n0 z src _ _ _ _ _ _ Kz M Z1 Zc (proj1 SP) (proj2 SP) (Gp Nt) RP C12 Cq3 Cm EX EF Rw Ct Dn Fl Start Nx).
Qed.
Theorem kid_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidT n0 z c r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. destruct (kid_level Start Nx H) as (dst & Run & Out & Hand). exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
End Kid.
