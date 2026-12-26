(* lin3ya3_z_xs4_line: lin3xs4_line over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ya0_z_w48_c_y01h_three lin3xs6_z_x07_site lin3xs6_z_x07_cross lin3x07_short lin3xs6_z_x07_short lin3xs6_z_x28_full lin3x31_line lin3x32_one lin3xs6_z_x32_one lin3x32_frame lin3xs6_z_x38_three lin3xe1_wire lin3e395_band lin3v05_end lin3i22_rear lin3ya0_z_xe5_level lin3ya0_z_xg2_root lin3ya0_z_xk4_wide.
From L3 Require lin3ya0_z_ex6u_fast lin3xg2_level lin3ya0_z_xg2_level lin3xg2_dates lin3ya0_z_xh4_pass lin3ya0_z_xi3_level lin3xs6_z_xi3_wake lin3ya0_z_xj2_pass lin3ya0_z_xm9_pass lin3xf3_level lin3ya0_z_xf3_level lin3ya0_z_xf3_olevel lin3ya0_z_xf3_qlevel.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs4_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition LinePass N : Prop := exists fr qe,lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr qe /\ lin3x07_short.qeShort N<=qe<=lin3x07_short.qeShort N+8.
Definition LineRest N : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> LinePass N ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Definition passAny (k:nat) (Q:Z) : bool :=
 if lin3ya0_z_w48_c_y01g_num.oneT k Q then true else if lin3ya0_z_w48_c_y01g_num.twoT k Q then true else if lin3ya0_z_w48_c_y01g_num.shortT k Q then true else if lin3ya0_z_w48_c_y01g_num.fullT k Q then true
 else if lin3ya0_z_w48_c_y01h_three.threeT k Q then true else if lin3ya0_z_w48_c_y01g_num.fourT k Q then true else if lin3ya0_z_xh4_pass.shortT2 k Q then true else if lin3ya0_z_xj2_pass.fourLeanT k Q then true
 else if lin3ya0_z_xm9_pass.twoLeanT k Q then true else lin3ya0_z_xi3_level.collT k Q.
Theorem pass_any N Q : 9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> passAny (level N) Q=true -> LinePass N.
Proof.
 intros K9 K41 Tu H. assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9). unfold passAny in H. unfold LinePass.
 destruct (lin3ya0_z_w48_c_y01g_num.oneT (level N) Q) eqn:E1.
 { pose proof E1 as F. unfold lin3ya0_z_w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x32_one.pass_oneF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.one_ok _ _ K7 Tu E1))|]. rewrite (lin3x32_one.size_one _ K9 K41:lin3xs6_z_x32_one.qeOne _=_). split;[apply le_n|apply Nat.le_add_r]. }
 destruct (lin3ya0_z_w48_c_y01g_num.twoT (level N) Q) eqn:E2.
 { pose proof E2 as F. unfold lin3ya0_z_w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x07_cross.pass_twoF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.two_ok _ _ K7 Tu E2))|]. rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r]. }
 destruct (lin3ya0_z_w48_c_y01g_num.shortT (level N) Q) eqn:E3.
 { pose proof E3 as F. unfold lin3ya0_z_w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3ya0_z_w48_c_y01g_num.short_ok _ _ K9 Tu E3) as (S1 & S2).
   do 2 eexists. split;[exact (lin3xs6_z_x07_short.pass_shortF _ K41 K9 Ga S1 S2)|]. split;[apply le_n|apply Nat.le_add_r]. }
 destruct (lin3ya0_z_w48_c_y01g_num.fullT (level N) Q) eqn:E4.
 { pose proof E4 as F. unfold lin3ya0_z_w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x28_full.pass_fullF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.fullb_ok _ _ K9 Tu E4))|exact (lin3x31_line.qe_near _)]. }
 destruct (lin3ya0_z_w48_c_y01h_three.threeT (level N) Q) eqn:E5.
 { pose proof E5 as F. unfold lin3ya0_z_w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x38_three.pass_threeF _ K41 K9 Ga (lin3ya0_z_w48_c_y01h_three.three_ok _ _ K9 Tu E5))|exact (lin3x31_line.qe_near _)]. }
 destruct (lin3ya0_z_w48_c_y01g_num.fourT (level N) Q) eqn:E6.
 { pose proof E6 as F. unfold lin3ya0_z_w48_c_y01g_num.fourT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x07_cross.pass_fourF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.four_ok _ _ K7 Tu E6))|]. rewrite (lin3xe1_wire.size_four _ K9 K41). enough (A8:forall x,x<=S x<=x+8) by exact (A8 (lin3x07_short.qeShort N)). clear. intro. lia. }
 destruct (lin3ya0_z_xh4_pass.shortT2 (level N) Q) eqn:E7;[do 2 eexists;exact (lin3ya0_z_xh4_pass.pass_short2 N Q K9 Tu K41 E7)|].
 destruct (lin3ya0_z_xj2_pass.fourLeanT (level N) Q) eqn:E8.
 { do 2 eexists. split;[exact (lin3ya0_z_xj2_pass.pass_lean N Q K9 Tu K41 E8)|]. rewrite (lin3xe1_wire.size_four _ K9 K41). enough (A8:forall x,x<=S x<=x+8) by exact (A8 (lin3x07_short.qeShort N)). clear. intro. lia. }
 destruct (lin3ya0_z_xm9_pass.twoLeanT (level N) Q) eqn:E9.
 { destruct (lin3ya0_z_xm9_pass.pass_two_num N Q K9 Tu K41 E9) as (fr & Pa). exists fr. eexists. split;[exact Pa|]. rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r]. }
 pose proof H as F. unfold lin3ya0_z_xi3_level.collT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
 destruct (lin3ya0_z_xi3_level.coll_ok N _ K9 Tu H) as (C1 & C2 & Ev).
 do 2 eexists. split;[exact (lin3xs6_z_xi3_wake.pass_collF N K41 K9 Ga C1 C2 Ev)|]. enough (A8:forall x,x<=S x<=x+8) by exact (A8 (lin3x07_short.qeShort N)). clear. intro. lia.
Qed.
Definition factsOf N (r:LineLevel) : Prop := lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Theorem rest_any tab root N r : lin3ya0_z_xg2_level.tableSound tab -> lin3xg2_level.rootSound root -> lin3ya0_z_xg2_level.baseG tab root N (lin3xe1_wire.asPass r)=true -> LineRest N /\ factsOf N r.
Proof.
 intros Tab Root T. split;[|exact (lin3ya0_z_xg2_level.facts_n tab root N _ T)]. intros src dst0 Start Run En (fr & qe & Pa & Near).
 exact (lin3ya0_z_xg2_level.line_pass tab root Tab Root N (lin3xe1_wire.asPass r) src dst0 Start Run En fr qe T ltac:(discriminate) ltac:(discriminate) Pa Near).
Qed.
Theorem rest_low N r : lin3ya0_z_xf3_olevel.baseO N r=true -> LineRest N /\ factsOf N r.
Proof.
 intro T. destruct (lin3xg2_level.big N (lin3ya0_z_xf3_olevel.fiveO N r T)) as (z & E). subst N. pose proof (proj1 (lin3ya0_z_xf3_olevel.class_ok z r T)) as (_ & (K9 & _) & K41 & _).
 split;[|exact (conj (lin3ya0_z_xf3_olevel.turn_t z r T) (conj K9 K41))]. intros src dst0 Start Run En (fr & qe & Pa & Near). cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (lin3ya0_z_xf3_olevel.core_low z r T src dst0 Start Run En fr qe Pa Near).
Qed.
Theorem rest_one N r : lin3ya0_z_xf3_qlevel.baseO N r=true -> LineRest N /\ factsOf N r.
Proof.
 intro T. destruct (lin3xg2_level.big N (lin3ya0_z_xf3_qlevel.fiveO N r T)) as (z & E). subst N. pose proof (proj1 (lin3ya0_z_xf3_qlevel.class_ok z r T)) as (_ & (K9 & _) & K41 & _).
 split;[|exact (conj (lin3ya0_z_xf3_qlevel.turn_t z r T) (conj K9 K41))]. intros src dst0 Start Run En (fr & qe & Pa & Near). cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (lin3ya0_z_xf3_qlevel.core_one z r T src dst0 Start Run En fr qe Pa Near).
Qed.
Theorem rest_third N r : lin3ya0_z_xf3_level.baseX N r=true -> LineRest N /\ factsOf N r.
Proof.
 intro T. destruct (lin3xg2_level.big N (lin3ya0_z_xf3_level.fiveX N r T)) as (z & E). subst N. pose proof (proj1 (lin3ya0_z_xf3_level.class_ok z r T)) as (_ & (K9 & _) & K41 & _).
 split;[|exact (conj (lin3ya0_z_xf3_level.turn_t z r T) (conj K9 K41))]. intros src dst0 Start Run En (fr & qe & Pa & Near). cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 exact (lin3ya0_z_xf3_level.core_third z r T src dst0 Start Run En fr qe Pa Near).
Qed.
Definition restT (N:nat) (r:LineLevel) : bool :=
 if lin3ya0_z_xg2_level.baseG (lin3xg2_dates.onRow lin3ya0_z_xk4_wide.rowsK) lin3ya0_z_xe5_level.rootT32 N (lin3xe1_wire.asPass r) then true else if lin3ya0_z_xf3_olevel.baseO N r then true else if lin3ya0_z_xf3_qlevel.baseO N r then true else lin3ya0_z_xf3_level.baseX N r.
Definition lineProdT (N:nat) (r:LineLevel) : bool := passAny (level N) (lQ r) &&& restT N r.
Theorem rest_ok N r : restT N r=true -> LineRest N /\ factsOf N r.
Proof.
 intro H. unfold restT in H. destruct (lin3ya0_z_xg2_level.baseG _ _ _ _) eqn:E1;[exact (rest_any _ _ N r lin3ya0_z_xk4_wide.tableK_sound lin3ya0_z_xg2_root.root32_sound E1)|].
 destruct (lin3ya0_z_xf3_olevel.baseO N r) eqn:E2;[exact (rest_low N r E2)|]. destruct (lin3ya0_z_xf3_qlevel.baseO N r) eqn:E3;[exact (rest_one N r E3)|exact (rest_third N r H)].
Qed.
Definition restF (N:nat) (r:LineLevel) : bool :=
 if lin3ya0_z_xg2_level.baseG (lin3xg2_dates.onRow lin3ya0_z_xk4_wide.rowsKF) lin3ya0_z_xe5_level.rootT32 N (lin3xe1_wire.asPass r) then true else if lin3ya0_z_xf3_olevel.headO N r &&& lin3ya0_z_xf3_olevel.tableOF N r then true
 else if lin3ya0_z_xf3_qlevel.headO N r &&& lin3ya0_z_xf3_qlevel.tableOF N r then true else
 lin3xf3_level.lastT r &&& classT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&& lin3ya0_z_xf3_level.rootsX N r &&& lin3ya0_z_xf3_level.tableXF N r.
Definition lineProdF (N:nat) (r:LineLevel) : bool := passAny (level N) (lQ r) &&& restF N r.
Theorem line_prod_eq N r : lineProdF N r=lineProdT N r.
Proof.
 unfold lineProdF,lineProdT,restF,restT,lin3ya0_z_xf3_olevel.baseO,lin3ya0_z_xf3_qlevel.baseO,lin3ya0_z_xf3_level.baseX,lin3ya0_z_xg2_level.baseG.
 rewrite lin3ya0_z_xk4_wide.onRow_K. unfold lin3ya0_z_xf3_olevel.tableOF,lin3ya0_z_xf3_olevel.tableO,lin3ya0_z_xf3_qlevel.tableOF,lin3ya0_z_xf3_qlevel.tableO,lin3ya0_z_xf3_level.tableXF,lin3ya0_z_xf3_level.tableX.
 rewrite !lin3ya0_z_ex6u_fast.rows_l,lin3ya0_z_xf3_level.rows_x. reflexivity.
Qed.
End WidthS.
