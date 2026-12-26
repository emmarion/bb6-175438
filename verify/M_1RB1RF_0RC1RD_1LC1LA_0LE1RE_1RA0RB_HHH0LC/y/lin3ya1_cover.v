(* lin3ya1_cover (stage lin3ya1, by hand): THE TWO PROVED COVERS PLUGGED INTO THE LEVEL STEP (pinch and fold).
   rootgap_cover: lin3xv2_cover.root_cover over the base (no cap), sharpened: it names the root CLASS, so that the rows are told only (seen date, front class); the gaps are lin3xv2_cover's own predicates.
   step_from_rows: stop cover x root cover x a rows statement (hypothesis: there is no rows cover yet) give the step, or a named gap.
   K3 (row two's toll) and K6 (one visit) are the couplings; they are disjuncts of the gap, not hypotheses.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3ya0_width lin3xv1_cover lin3xv1_kid lin3xv1_kidm lin3ya8_z_xv1_kidm lin3ya8_z_xu1_kid lin3xv2_cover lin3ya8_z_xv2_cover lin3xt2_prod lin3ya8_z_xt2_even lin3xt2_even lin3xt7_root lin3xs4_roots lin3ya3_z_xs4_roots lin3ya3_z_xs4_parts lin3ya3_z_xs4_stop lin3xh1_root lin3xh1_contact lin3w43_face lin3e772_index lin3i08_join lin3w22_mid lin3e774_residue.
From L3 Require lin3e83_law lin3e671_law lin3e695_law lin3e696_last lin3e699_guard lin3e9_unit lin3e227_upper lin3e223_place lin3x05_guard lin3e786_switch lin3xv1_margin lin3ya3_z_xs4_reg.
From L3 Require Import lin3e221_loop lin3y03_num lin3ex1_levels lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_roots lin3ya1_all.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation Vis := lin3ya3_z_xs4_parts.Vis.
Local Notation F1 := lin3f27_link.F1.
Local Open Scope nat_scope.
(* two more classes: the lean root at an even date (no blank rear: rows of the SZero kind do not follow it), and the wide occupied root, at one visit only *)
Definition rootEven (n0 z:nat) : Prop := exists f,forall mm,Vis n0 mm -> rootC n0 z (rootDate (level (S n0))) f mm.
Definition rootWide (n0 z:nat) : Prop := rootC n0 z (S (rootDate (level (S n0)))) F1 (S (lastTurn (level (S n0)))).
Definition rowsEven (n0 z:nat) : Prop := forall f,rowsC n0 z (rootDate (level (S n0))) f.
(* what the root cover leaves open; mm is the visit count of the stop *)
Definition rootGap (n0 mm:nat) : Prop := let k:=level (S n0) in lin3xv2_cover.GAP_mid_one k \/ lin3xv2_cover.GAP_occ_one k \/ lin3xv2_cover.GAP_occ_three k \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k
 \/ lin3xv2_cover.COUPLED_K3 k \/ lin3xv2_cover.COUPLED_K6 n0 mm.
Theorem rootgap_cover n0 z mm : level (S n0)=z+7 -> 1<=z -> Vis n0 mm ->
 rootPlain n0 z \/ rootOdd1 n0 z \/ rootOdd3 n0 z \/ rootEven n0 z \/ (mm=S (lastTurn (level (S n0))) /\ rootWide n0 z) \/ rootGap n0 mm.
Proof.
 intros Kz Z1 V. unfold rootGap. cbv zeta. pose proof (k7r n0 z Kz) as K. pose proof (lin3xv2_cover.X_big n0 z Kz) as XB. pose proof (p64 n0 z Kz Z1) as P64. pose proof (bigC n0 z Kz) as Big.
 set (k:=level (S n0)) in *. set (P:=upperP k) in *. set (C:=rootDate k) in *. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 destruct (lin3xv2_cover.first_dec k C) as [F|NF];[left;exact (first_of n0 z Kz Z1 F)|].
 assert (Fu:lin3e696_last.rootFull k C <-> (lin3e227_upper.tollL P<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (lin3e227_upper.tollL P) (contact k)) as [T|T];[left;exact (full_of n0 z Kz Z1 (proj2 Fu T) NF)|].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 - destruct (Z_le_gt_dec (contact k) (lin3e9_unit.AP P)) as [XA|XA].
   { left. apply (void_of n0 z Kz Z1). split;[exact Ev|exact XA]. }
   destruct (Z_le_gt_dec (100*contact k) (1066*4^Z.of_nat P)) as [B|B].
   { do 3 right. left. assert (Bd:lin3xt2_even.evenBand k) by (split;[split;fold P;lia|fold P;exact B]). exists (lin3xt2_prod.gF (lin3xt2_even.evenR k)). intros m Vm. exists (lin3xt2_even.evenR k). split;[reflexivity|].
     split;[exact (lin3xt2_even.even_law n0 K Ev (proj1 Bd))|]. intros _. exact (lin3ya8_z_xt2_even.even_walk n0 z m Kz P64 Big ltac:(pose proof (lin3xv1_margin.root_margin3 k K) as Mg;exact Mg) Ev Bd Vm). }
   do 5 right. do 4 right. left. split;[exact Ev|split;fold P;lia].
 - assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia). clear Od.
   destruct (Z_le_gt_dec (contact k) (lin3e9_unit.AP P)) as [XA|XA];[|do 5 right;do 3 right;left;split;[exact O|split;fold P;lia]].
   assert (M4:C mod 4=1 \/ C mod 4=3) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));lia).
   destruct (Z_le_gt_dec (12*Z.of_nat P+16+4*contact k) (16*4^Z.of_nat P)) as [A16|A16].
   + destruct M4 as [M|M].
     * destruct (lin3xt7_root.occ_tri k O A16) as [L|[Mi|H]].
       -- right. left. exact (odd1_of n0 z Kz Z1 M (or_introl L)).
       -- do 5 right. left. split;[exact M|]. unfold lin3w22_mid.midBand,lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in Mi. rewrite lin3i08_join.root_scale in Mi. exact Mi.
       -- right. left. exact (odd1_of n0 z Kz Z1 M (or_intror H)).
     * destruct (lin3e786_switch.secondToll k) eqn:Tl;[do 2 right;left;exact (odd3_of n0 z Kz Z1 M Tl (lin3xt7_root.occ_tri k O A16))|].
       do 5 right. do 5 right. left. split;[exact M|split;[split;[exact XA|exact A16]|exact Tl]].
   + destruct M4 as [M|M];[|do 5 right;do 2 right;left;split;[exact M|split;fold P;lia]].
     destruct (Z_le_gt_dec (12*Z.of_nat P+16+4*contact k) (22*4^Z.of_nat P)) as [A22|A22];[|do 5 right;right;left;split;[exact M|split;fold P;lia]].
     destruct V as [E|(E & _)].
     * do 4 right. left. split;[exact E|].
       assert (W:lin3xh1_contact.highW k) by (unfold lin3xh1_contact.highW,lin3e772_index.chargeAt;cbv zeta;rewrite lin3i08_join.root_scale;fold P;lia).
       destruct (lin3xh1_root.facts_w k K M W) as (Pr & XA' & X5).
       refine (old_rootC n0 z _ (S C) (lin3xs4_roots.occR n0 F1) Kz (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high (S n0) K M Pr)) _).
       exact (lin3ya3_z_xs4_roots.occ_root n0 z Kz P64 Big F1 _ O XA' X5 (or_introl (conj M eq_refl)) (or_introl eq_refl)).
     * do 5 right. do 6 right. unfold lin3xv2_cover.COUPLED_K6. cbv zeta. split;[exact M|split;[split;[fold k P;lia|exact XA]|exact E]].
Qed.
(* THE ROWS, still a hypothesis: for each root class, the rows it can be followed by *)
Definition rowsFor (n0 z:nat) (GW:Prop) : Prop := (rootPlain n0 z -> rowsPlain n0 z \/ GW) /\ (rootOdd1 n0 z \/ rootWide n0 z -> rowsOdd1 n0 z \/ GW) /\ (rootOdd3 n0 z -> rowsOdd3 n0 z \/ GW) /\ (rootEven n0 z -> rowsEven n0 z \/ GW).
Theorem step_from_rows n0 z (GW:Prop) : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> rowsFor n0 z GW ->
 regStep n0 z \/ stopGap (level (S n0)) \/ (exists mm,StopOK (S n0) z mm /\ rootGap n0 mm) \/ GW.
Proof.
 intros Kz Z1 M (W0 & W1 & W3 & WE). destruct (stop_covered n0 z Kz Z1 M) as [(mm & Sk)|G];[|right;left;exact G]. pose proof (stop_vis n0 z mm Sk) as Vi.
 assert (Fin:regGood n0 z -> regStep n0 z) by exact (reg_parts_step n0 z Kz Z1).
 destruct (rootgap_cover n0 z mm Kz Z1 Vi) as [R|[R|[R|[R|[(E & R)|G]]]]];[| | | | |right;right;left;exists mm;exact (conj Sk G)].
 - destruct (W0 R) as [Rw|G];[|tauto]. left. apply Fin. exists mm. split;[exact Sk|]. split;[exact Vi|]. destruct R as ((f & Rc) & Rb). destruct Rw as [Rw|Rw];[left|right;exact (conj (Rb mm Vi) Rw)]. do 2 eexists. exact (conj (Rc mm Vi) (Rw f)).
 - destruct (W1 (or_introl R)) as [Rw|G];[|tauto]. left. apply Fin. exists mm. split;[exact Sk|]. split;[exact Vi|]. left. do 2 eexists. exact (conj (R mm Vi) Rw).
 - destruct (W3 R) as [Rw|G];[|tauto]. left. apply Fin. exists mm. split;[exact Sk|]. split;[exact Vi|]. left. do 2 eexists. exact (conj (R mm Vi) Rw).
 - destruct (WE R) as [Rw|G];[|tauto]. left. apply Fin. exists mm. split;[exact Sk|]. split;[exact Vi|]. destruct R as (f & Rc). left. do 2 eexists. exact (conj (Rc mm Vi) (Rw f)).
 - destruct (W1 (or_intror R)) as [Rw|G];[|tauto]. left. apply Fin. exists mm. split;[exact Sk|]. split;[exact Vi|]. left. do 2 eexists. rewrite E. exact (conj R Rw).
Qed.
(* THE CHILD: the stop cover (lin3xv1_kidm over the base) with its four gaps; StopM serves occupied, unoccupied and seed-gap-free First roots alike *)
Definition kidGap (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ lin3xv1_kid.KID_merge_four k \/ lin3xv1_kidm.KID_toll k.
Theorem kid_covered n0 z : level (S n0)=z+7 -> level (S n0) mod 4=0 -> (exists hh cb,lin3ya8_z_xu1_kid.StopM (S n0) hh cb) \/ kidGap (level (S n0)).
Proof. intros Kz K4. exact (@lin3ya8_z_xv1_kidm.kid_cover_m lin3ya0_width.w1024 (S n0) z Kz K4 (scale64 (level (S n0)) ltac:(clear - Kz;lia))). Qed.
(* THE CONDITIONAL THEOREM WITH THE PROVED COVERS IN IT.  Pinch and fold owe rows only; the child owes what follows its stop; the line owes its own cover.  A halt gives a level >= 287 in a named gap. *)
Definition owesR (GW GH GL GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => kidRest lin3ya8_z_xu1_kid.StopM (k-5) (k-7) \/ GH k | 1 => lineOwes GL GT k | _ => rowsFor (k-5) (k-7) (GW k) end.
Definition openGap (GW GH GL GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => kidGap k \/ GH k | 1 => GL k \/ GT k
 | _ => stopGap k \/ (exists mm,StopOK (k-4) (k-7) mm /\ rootGap (k-5) mm) \/ GW k end.
Theorem owesR_step GW GH GL GT k : 9<=k -> owesR GW GH GL GT k -> stepAt k \/ openGap GW GH GL GT k.
Proof.
 intros K H. assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia). assert (E4:S (k-5)=k-4) by (clear - K;lia).
 pose proof (kid_stepAt k K) as Sk. pose proof (line_stepAt k K) as Sl. pose proof (reg_stepAt k K) as Sr. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 unfold owesR,openGap in *. destruct (k mod 4) as [|[|m]] eqn:M.
 - pose proof (kid_covered (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(rewrite E;exact M)) as A. rewrite E in A. destruct (kid_cover _ (k-5) (k-7) (kidGap k) (GH k) A H) as [S|G];[left;exact (Sk eq_refl S)|right;exact G].
 - destruct H as (A & C0 & C1). destruct (line_cover (k-4) (GL k) (GT k) A C0 C1) as [S|G];[left;exact (Sl eq_refl (line_parts_step _ S))|right;exact G].
 - assert (M':S (S m)=2 \/ S (S m)=3) by (clear - B;lia).
   destruct (step_from_rows (k-5) (k-7) (GW k) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E,M;exact M') H) as [S|G];[left;exact (Sr M' S)|right;rewrite E,E4 in G;exact G].
Qed.
Theorem halt_in_open_gap GW GH GL GT :
 (forall k,287<=k -> coverP checkR checkL k \/ stepAt k \/ owesR GW GH GL GT k) -> halts tm c0 -> exists k,287<=k /\ openGap GW GH GL GT k.
Proof.
 intro H. apply (halt_in_gap _ checkR checkL checkR_sound checkL_sound). intros k K. destruct (H k K) as [C|[C|C]];[left;exact C|right;left;exact C|right].
 exact (owesR_step GW GH GL GT k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C).
Qed.
Corollary never_halts_off_gaps GW GH GL GT :
 (forall k,287<=k -> coverP checkR checkL k \/ stepAt k \/ (owesR GW GH GL GT k /\ ~openGap GW GH GL GT k)) -> ~halts tm c0.
Proof.
 intro H. apply levels_never. intros k K. destruct (H k K) as [C|[C|(C & N)]];[left;exact C|right;exact C|right].
 destruct (owesR_step GW GH GL GT k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C) as [S|G];[exact S|destruct (N G)].
Qed.
(* lin3xv2's own form plugs in as well: any root of ROOT_OK with rows for its date and front gives the step *)
Theorem step_from_ROOT_OK n0 z mm : level (S n0)=z+7 -> 1<=z -> StopOK (S n0) z mm -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm ->
 (forall Cr f,rootC n0 z Cr f mm -> rowsC n0 z Cr f) -> regStep n0 z.
Proof.
 intros Kz Z1 Sk (Cr & R & W & L) Rw. apply (reg_parts_step n0 z Kz Z1). exists mm. split;[exact Sk|]. split;[exact (stop_vis n0 z mm Sk)|]. left. exists Cr,(lin3xt2_prod.gF R).
 assert (Rc:rootC n0 z Cr (lin3xt2_prod.gF R) mm) by (exists R;exact (conj eq_refl (conj L W))). exact (conj Rc (Rw _ _ Rc)).
Qed.
