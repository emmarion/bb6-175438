(* lin3ya8_z_xs9_kid: lin3xs9_kid over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3w41_band.
From L3 Require lin3ya8_z_xs9_part lin3ya8_z_xs9_head lin3ya8_z_xs9_lift lin3ya8_z_xs9_gone lin3ya0_z_xe9_kid lin3xe9_child lin3ya0_z_x92_level lin3ya0_z_xk0_kid lin3v23_head lin3xs6_z_v23_head lin3ex4_kid lin3ya0_z_ex4_kid lin3b2_rle lin3e223_place lin3e257_measured lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3v05_end lin3v18_second lin3v19_floor lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3w07_pair lin3w24_tight lin3xs6_z_w24_tight lin3xs6_z_w37_chain lin3w37_stop lin3w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w17_rest lin3ya0_z_w48_c_w17_step lin3ya0_z_w48_c_w24_two lin3w48_c_w37_level lin3w48_c_w41_level lin3x04_dec lin3xs6_z_x04_dec lin3xs6_z_x32_frame lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs9_kid.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation stopAny := lin3ya8_z_xs9_part.stopAny.
Local Notation rootAny := lin3ya8_z_xs9_part.rootAny.
Local Notation childHeadX := lin3xs6_z_w37_chain.childHeadX.
Local Notation childRowsW := lin3xs6_z_w37_chain.childRowsW.
Definition StopAny n hh cb : Prop := sizesK n hh cb /\ exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ stopAny n TD hh cb.
Definition HeadAny n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizesK n hh cb -> stopAny n TD hh cb ->
 exists rc,rc<=3*upperP (level n)+9 /\ childHeadX la lb n TD hh rc cb mg fr.
Definition RowsAny n z la lb mg fr : Prop := entryPrices (level n) z /\ lin3e786_test.secondOK (level n)=true /\
 forall hh cb,sizesK n hh cb -> exists fo ws yhi,childRowsW la lb n z hh cb mg fr fo yhi ws.
Theorem product_any n0 z hh cb la lb mg fr (src:Q*tape) : let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> rootFirst k (rootDate k) -> StopAny n hh cb -> HeadAny n la lb mg fr -> RowsAny n z la lb mg fr ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros n k Kz K4 Z1 Fi (Sz & TD & Law & Stop) Head (EP & S2 & Rows) Start Nx.
 destruct (Head TD hh cb Sz Stop) as (rc & Rc & H). destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw).
 destruct (lin3xs6_z_w37_chain.child_step_sizedX _ _ n0 z TD hh rc cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) EP S2 (or_introl Fi) Law H Rw Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
Theorem stop_first n z s Q : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopF s=true -> stopP k s -> Z.of_nat q=Q -> (s=Lift -> liftT k Q=true \/ lin3ya0_z_x92_level.tollT k Q=true) ->
 rootDate k+4<=q -> 2*(8*k+64)<=rootDate k -> rootFirst k (rootDate k) -> StopAny n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Sf SP VQ Mk Cq Big Fi. assert (K:7<=k) by (clear -Ek;lia). assert (Cl:rootDate k<q) by (clear -Cq;lia).
 split;[exact (lin3ex4_kid.size_ok k s K)|].
 destruct (lin3ex4_kid.stopM s) as [mode|] eqn:Em.
 { destruct (lin3ya0_z_ex4_kid.stop_mode n z s mode Ek K4 Pk Em SP) as (Law & _ & StopT).
   eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n mode _ _ (StopT Fi))]. }
 destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4).
 destruct s;try discriminate Em;try discriminate Sf.
 - destruct (lin3ya0_z_xk0_kid.lean_mode n z ThreeLean Ek K4 Pk eq_refl SP) as (Law & _ & StopT).
   eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n _ _ _ (StopT Fi))].
 - cbn [stopP] in SP. cbv zeta in SP. pose proof (proj2 (proj2 (lin3w48_c_w37_level.wide_sides n z Ek Pk SP))) as Ln. pose proof (lin3w41_band.lift_wide k q SP) as Lf.
   exists (lin3w37_stop.wideTail n). split;[exact (lin3xe9_child.zero_child_site n z Ek K4 Lf Rm Cl)|exact (lin3ya8_z_xs9_lift.lift_stop_any n z Ek K4 Lf Rm U4 Ln Fi)].
 - cbn [stopP] in SP. cbv zeta in SP. exists (lin3w37_stop.wideTail n). split;[exact (lin3xe9_child.zero_child_site n z Ek K4 SP Rm Cl)|].
   destruct (Mk eq_refl) as [A|A].
   + exact (lin3ya8_z_xs9_lift.lift_stop_any n z Ek K4 SP Rm U4 (lift_ok k Q K Pk VQ A) Fi).
   + exact (lin3ya8_z_xs9_gone.gone_stop_any n z Ek K4 Pk SP (lin3ya0_z_xe9_kid.toll_ok k Q K ltac:(clear - VQ Cq;lia) VQ A) Rm U4 Cl Big Fi).
Qed.
Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Section Heads.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis C12 : 12<=C.
Hypothesis Cq4 : C+4<=q.
Hypothesis Fi : rootFirst k C.
Lemma K7n : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma root_any23 cb : 33<=cb -> C mod 4=2 \/ C mod 4=3 -> exists rc,rc<=3*P+9 /\ rootAny n rc cb.
Proof.
 intros C0 M. assert (X:exists rc,rootAny n rc cb).
 { destruct M as [M|M];eexists;[exact (lin3ya8_z_xs9_part.root_two n cb K7n Fi C12 M)|exact (lin3ya8_z_xs9_part.root_three n cb K7n ltac:(clear -C0;lia) Fi C12 M ltac:(clear -Cq4;lia))]. }
 destruct X as (rc & X). exists rc. split;[|exact X]. pose proof (proj2 (proj1 (proj2 X))) as Rc. cbv zeta in Rc. change (rc<=3*P+7) in Rc. clear -Rc. lia.
Qed.
Definition rowTwo : Prop := lin3w07_pair.secondEnds0 n \/ lin3w24_tight.secondEndsP n.
Lemma second_of f : rowTwo -> lin3xs6_z_v23_head.childSecondF n f (MG n) (FR n).
Proof. intros [E|E];[exact (lin3xs6_z_v23_head.child_second_anyF n z f Kz E)|exact (lin3xs6_z_w24_tight.child_second_tight n z f Kz E)]. Qed.
Theorem root23 : C mod 4=2 \/ C mod 4=3 -> lin3e786_switch.secondToll k=true -> rowTwo -> HeadAny n lin3v23_rows.lowaS lin3v23_rows.lowbS (MG n) (FR n).
Proof.
 intros M St E TD hh cb (C0 & _) Stop. destruct (root_any23 cb (proj1 C0) M) as (rc & Rc & Root). exists rc. split;[exact Rc|].
 exact (lin3ya8_z_xs9_part.head_any n TD hh rc cb _ _ K7n C0 Stop Root St (second_of true E)).
Qed.
Theorem root23_low : C mod 4=2 \/ C mod 4=3 -> lin3x04_dec.lowDec k ->
 HeadAny n lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU (21+botMg (lin3v18_second.spentFields k))%Z F1.
Proof.
 intros M Ld TD hh cb (C0 & _) Stop. destruct (root_any23 cb (proj1 C0) M) as (rc & Rc & Root). exists rc. split;[exact Rc|].
 destruct (lin3xs6_z_x04_dec.low_guard_dec n z Kz Ld) as (G & Fr). destruct Ld as (X4 & Toll & T4 & _).
 assert (Ev:horizonX k mod 2=0).
 { pose proof (Nat.div_mod (horizonX k) 4 ltac:(clear;lia)). pose proof (Nat.div_mod (horizonX k) 2 ltac:(clear;lia)). pose proof (Nat.mod_upper_bound (horizonX k) 2 ltac:(clear;lia)). clear G Fr Stop. lia. }
 assert (Xm:horizonX k<finalK k) by (clear -T4;lia).
 pose proof (lin3ya8_z_xs9_head.head_any_unpaid n TD hh rc cb _ _ K7n C0 Stop Root Toll Ev Xm G (le_n _) (le_n _)) as Head. cbv zeta in Head. rewrite Fr in Head. exact Head.
Qed.
Theorem root01 : C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker (secondD k) (initialUpper k) (finalK k) -> lin3e786_switch.secondToll k=true -> rowTwo -> HeadAny n lin3v23_rows.lowaS lin3v23_head.lowbZ (MG n) (FR n).
Proof.
 intros M St E TD hh cb (C0 & _) Stop. exists (3*P+9). split;[exact (le_n _)|]. assert (Cq3:C+3<=q) by (clear -Cq4;lia).
 destruct M as [M|(M & Wm)];[exact (lin3ya8_z_xs9_head.head_any01 n TD hh cb FE _ _ K7n C0 Stop Fi C12 Cq3 (or_introl (conj M eq_refl)) St (second_of false E))
  |exact (lin3ya8_z_xs9_head.head_any01 n TD hh cb lin3f27_link.FV _ _ K7n C0 Stop Fi C12 Cq3 (or_intror (conj M (conj eq_refl Wm))) St (second_of false E))].
Qed.
End Heads.
Section Step.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Lemma rows_tight : gW r=Tight -> k=z+7 -> (Z.of_nat z<=Z.of_nat z)%Z -> pK k=scaleT k -> Z.of_nat (finalK k)=callZ r -> childT k (row 2 r) (above z r) z=true -> lin3w48_c_w12_level.fronts (row 2 r) (above z r) z=F1 -> rowsP n0 z r ->
 lin3e786_switch.secondToll k=true /\ lin3w24_tight.secondEndsP n /\ forall la lb,RowsAny n z la lb (MG n) (FR n).
Proof.
 intros Ew Kz Zc EX EF Ct Fl Rw. assert (K:7<=k) by (clear - Kz;lia). unfold rowsP in Rw. rewrite Ew in Rw. destruct Rw as (Pt & T & _).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k _ _ _ K EX EF Pt) as (E2 & St & S2 & SP2).
 split;[exact St|]. split;[exact SP2|]. intros la lb. split;[exact (lin3ya0_z_w48_c_w17_rest.level_entry k z _ _ _ _ _ K Kz EX E2 T)|]. split;[exact S2|].
 intros hh cb Sz. pose proof (lin3f27_fold.botMg_bound (vK k)) as B. do 3 eexists. apply lin3xs6_z_w37_chain.rows_paidW.
 exact (lin3xs6_z_v23_rows.child_rows_dec4 la lb n z hh cb (21+botMg (vK k))%Z (botFront FE (vK k)) Kz ltac:(clear -B;lia) (lin3v23_low.low_floorR la lb n z hh cb Kz (proj2 (proj2 Sz))) Zc
   (lin3ya0_z_w48_c_w17_step.child_dec_rest n z _ _ _ _ _ Kz K EX E2 T Ct _ Fl)).
Qed.
Theorem first_step_any : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 k mod 4=0 -> lin3ex4_kid.isFirst (gR r)=true -> stopF (gS r)=true -> (gS r=Lift -> liftT k (gQ r)=true \/ lin3ya0_z_x92_level.tollT k (gQ r)=true) ->
 (gC r+4<=gQ r)%Z -> (gW r=Tight \/ (row 0 r+4<=callZ r)%Z) -> (gW r=Low2 -> (2<=gC r mod 4)%Z) ->
 match gW r with Paid|Odd3|Tight|Low2 => True | _ => False end ->
 commonT n0 z r=true -> childT k (row 2 r) (above z r) z=true ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx K4 If Sf Mk Cz Dn L2 Wk0 Cm Ct.
 destruct (reg_parts n0 z r Cm) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=Z.of_nat z)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ Cz;lia).
 assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate If;exact RP).
 pose proof (stop_first n z (gS r) (gQ r) Kz K4 Pk Sf SP VQ Mk Cq4 Big Fi) as Stop.
 pose proof (lin3ex4_kid.mod_all n0 r V) as Md.
 destruct (gW r) eqn:Ew;try (exfalso;exact Wk0).
 all: cycle -1.
 all: try (assert (Pw:lin3ex4_kid.paidRow (gW r)=true) by (rewrite Ew;reflexivity);
  destruct (lin3ya0_z_ex4_kid.rows_std n0 z r Kz K Zc EX EF Ct Fl Pw Rw ltac:(destruct Dn as [X|X];[discriminate X|exact X])) as (S2 & St & SE & Wm & EP & Rows);
  assert (RA:forall la lb,RowsAny n z la lb (MG n) (FR n)) by (intros la lb;split;[exact EP|split;[exact S2|intros hh cb Sz;exact (Rows la lb hh cb (proj2 (proj2 Sz)))]]);
  destruct Md as [(M & _)|[(M & _)|[(M & _)|(M & _)]]];
  [exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root01 n z Kz C12 Cq4 Fi (or_introl M) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root01 n z Kz C12 Cq4 Fi (or_intror (conj M Wm)) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root23 n z Kz C12 Cq4 Fi (or_introl M) St (or_introl SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root23 n z Kz C12 Cq4 Fi (or_intror M) St (or_introl SE)) (RA _ _) Start Nx)]).
 all: try (destruct (rows_tight Ew Kz Zc EX EF Ct Fl Rw) as (St & SE & RA); pose proof (tight_mark n K SE) as Wm;
  destruct Md as [(M & _)|[(M & _)|[(M & _)|(M & _)]]];
  [exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root01 n z Kz C12 Cq4 Fi (or_introl M) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root01 n z Kz C12 Cq4 Fi (or_intror (conj M Wm)) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root23 n z Kz C12 Cq4 Fi (or_introl M) St (or_intror SE)) (RA _ _) Start Nx)
  |exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root23 n z Kz C12 Cq4 Fi (or_intror M) St (or_intror SE)) (RA _ _) Start Nx)]).
 all: destruct (lin3ya0_z_ex4_kid.rows_low n0 z r Kz K Zc EX EF Ct Fl Ew Rw) as (S2 & Ld & EP & Rows); specialize (L2 eq_refl);
  assert (M:C mod 4=2 \/ C mod 4=3) by (destruct Md as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz L2;lia|exfalso;clear -Mz L2;lia|left;exact M|right;exact M]);
  exact (product_any n0 z _ _ _ _ _ _ src Kz K4 Z1 Fi Stop (root23_low n z Kz C12 Cq4 Fi M Ld) (conj EP (conj S2 (fun hh cb Sz=>Rows _ _ hh cb (proj2 (proj2 Sz))))) Start Nx).
Qed.
End Step.
End WidthS.
