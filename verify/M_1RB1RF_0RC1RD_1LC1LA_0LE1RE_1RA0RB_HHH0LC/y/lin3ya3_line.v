(* lin3ya3_line, by hand (stage lin3ya3): THE LINE PRODUCT STATED ONCE, over the base lin3ya0: pass test and rest test are arguments, their soundness hypotheses.
   LineStop N e: the last root visit is the last turn (e=0: lin3xs4_line.LinePass, a passF of near exit size) or comes one turn later (e=1: the Lift stop lin3x07_four.fourLift, which is no passF).
   RestAt N e: root and rows walk after ANY stop of kind e.  A line branch = lineG p rt with passSound e p and restSound e rt, the same e.  A later stop costs one test and one lemma, for both kinds.
   Same shape as lineProdT (lin3xs4), lineProdM (lin3xu1), and as liftAll / liftZero, whose stop test and rest test are taken apart here.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3r_rules lin3w48_fast lin3e221_loop lin3xh0_line lin3ya0_free.
From L3 Require lin3x32_frame lin3xs6_z_x07_four lin3xg2_level lin3y01h_cap lin3y03_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya3_z_xu1_pass lin3ya0_z_exe_level lin3ya0_z_exeb_level lin3ya0_z_exe_zero lin3exeb_level lin3exe_level lin3ya0_z_w48_c_y01g_num lin3w48_c_y01g_num lin3ya0_z_xh0_fastgen lin3ya0_z_xg8_line lin3ya0_z_ex6u_fast lin3ya0_z_ex6u_base.
Local Open Scope nat_scope.
Local Notation lQ := lin3ex6u_base.lQ.
Section WidthS.
Context {wdt:Width}.
Definition LineStop N (e:nat) : Prop := match e with O => lin3ya3_z_xs4_line.LinePass N | _ => lin3xs6_z_x07_four.fourLift N end.
Definition RestAt N (e:nat) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> LineStop N e -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
Definition passTest : Type := nat->Z->bool.
Definition restTest : Type := nat->lin3ex6u_base.LineLevel->bool.
Definition passSound (e:nat) (p:passTest) : Prop := forall N Q,9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> p (level N) Q=true -> LineStop N e.
Definition restSound (e:nat) (rt:restTest) : Prop := forall N r,rt N r=true -> RestAt N e /\ lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Definition lineG (p:passTest) (rt:restTest) (N:nat) (t:anyLine) : bool := match t with Line r => p (level N) (lQ r) &&& rt N r | _ => false end.
Theorem line_sound e p rt : passSound e p -> restSound e rt -> lineSoundF (lineG p rt).
Proof.
 intros P R N t src dst0 St Run En H. destruct t as [r|r];cbn [lineG] in H;[|discriminate H]. apply lin3y03_num.both in H. destruct H as (A & B).
 destruct (R N r B) as (Go & Tu & K9 & K41). exact (Go src dst0 St Run En (P N _ K9 K41 Tu A)).
Qed.
Theorem line_keep p rt p' rt' N t : (forall k Q,p k Q=true -> p' k Q=true) -> (forall r,rt N r=true -> rt' N r=true) -> lineG p rt N t=true -> lineG p' rt' N t=true.
Proof. intros A B H. destruct t as [r|r];cbn [lineG] in *;[|exact H]. apply lin3y03_num.both in H. destruct H as (X & Y). rewrite (A _ _ X). exact (B _ Y). Qed.
(* alternatives: more passes, more rests *)
Definition orP (a b:passTest) : passTest := fun k Q => if a k Q then true else b k Q.
Definition orT (a b:restTest) : restTest := fun N r => if a N r then true else b N r.
Theorem orP_sound e a b : passSound e a -> passSound e b -> passSound e (orP a b).
Proof. intros A B N Q K9 K41 Tu H. unfold orP in H. destruct (a (level N) Q) eqn:E;[exact (A N Q K9 K41 Tu E)|exact (B N Q K9 K41 Tu H)]. Qed.
Theorem orT_sound e a b : restSound e a -> restSound e b -> restSound e (orT a b).
Proof. intros A B N r H. unfold orT in H. destruct (a N r) eqn:E;[exact (A N r E)|exact (B N r H)]. Qed.
Lemma orT_keep a b N r : b N r=true -> orT a b N r=true. Proof. intro H. unfold orT. destruct (a N r);[reflexivity|exact H]. Qed.
Lemma orT_new a b N r : a N r=true -> orT a b N r=true. Proof. intro H. unfold orT. rewrite H. reflexivity. Qed.
(* INSTANCES, e=0: the ten passes of lin3xs4 and the lean CrossThree of lin3xt6 (passM), over the rests of lin3xs4 *)
Theorem passM_sound : passSound 0 lin3ya3_z_xu1_pass.passM.
Proof. intros N Q K9 K41 Tu H. exact (lin3ya3_z_xu1_pass.pass_M N Q K9 K41 Tu H). Qed.
Theorem rest_sound : restSound 0 lin3ya3_z_xs4_line.restT.
Proof. intros N r H. destruct (lin3ya3_z_xs4_line.rest_ok N r H) as (R & Tu & K9 & K41). split;[exact R|exact (conj Tu (conj K9 K41))]. Qed.
(* INSTANCES, e=1: the Lift stop, both parities of the turns (lin3exeb's band), over the ordinary root (liftBase) and over a root whose own marker 0 is reached at the last turn (zeroBase) *)
Theorem band_sound : passSound 1 lin3ya0_z_exeb_level.bandT.
Proof. intros N Q K9 K41 Tu H. exact (lin3ya0_z_exeb_level.band_ok N Q K9 Tu H). Qed.
Theorem lift_rest : restSound 1 lin3ya0_z_exe_level.liftBase.
Proof.
 intros N r T. assert (F:5<=N) by (pose proof T as T1;unfold lin3ya0_z_exe_level.liftBase,lin3xs6_z_ex6u_base.classT in T1;repeat rewrite lin3y01h_cap.lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (lin3xg2_level.big N F) as (z & E). subst N.
 pose proof (proj1 (lin3ya0_z_exe_level.class_ok z r T)) as (_ & K9 & M4 & _). split;[|exact (conj (lin3ya0_z_exe_level.turn_t z r T) (conj (proj1 K9) M4))].
 intros src dst0 St Run En Fo. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. destruct (lin3exeb_level.five_of _ (proj1 K9) M4) as (s & Es).
 exact (lin3ya0_z_exeb_level.core_lift z r T src dst0 St Run En s Es Fo).
Qed.
Theorem zero_rest : restSound 1 lin3ya0_z_exe_zero.zeroBase.
Proof.
 intros N r T. assert (F:5<=N) by (pose proof T as T1;unfold lin3ya0_z_exe_zero.zeroBase,lin3xs6_z_ex6u_base.classT in T1;repeat rewrite lin3y01h_cap.lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (lin3xg2_level.big N F) as (z & E). subst N.
 pose proof (proj1 (lin3ya0_z_exe_zero.class_ok z r T)) as (_ & K9 & M4 & _). split;[|exact (conj (proj1 (lin3ya0_z_exe_zero.roots z r T)) (conj (proj1 K9) M4))].
 intros src dst0 St Run En Fo. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. destruct (lin3exeb_level.five_of _ (proj1 K9) M4) as (s & Es).
 exact (lin3ya0_z_exe_zero.core_zero z r T src dst0 St Run En s Es Fo).
Qed.
Definition lineT0 : nat->anyLine->bool := lineG lin3ya3_z_xu1_pass.passM lin3ya3_z_xs4_line.restT.
Definition lineT1 : nat->anyLine->bool := lineG lin3ya0_z_exeb_level.bandT (orT lin3ya0_z_exe_level.liftBase lin3ya0_z_exe_zero.zeroBase).
Definition lineT : nat->anyLine->bool := orL lineT0 lineT1.
Theorem lineT_line : lineSoundF lineT.
Proof. exact (orL_line _ _ (line_sound 0 _ _ passM_sound rest_sound) (line_sound 1 _ _ band_sound (orT_sound 1 _ _ lift_rest zero_rest))). Qed.
(* the two old checkers of this stop are instances; liftZero gains the levels 5 mod 8 (first: 309) *)
Theorem lift_in N r : lin3ya0_z_exeb_level.liftAll N r=true -> lineT N (Line r)=true.
Proof. intro H. apply orL_keep. unfold lin3ya0_z_exeb_level.liftAll in H. apply lin3y03_num.both in H. destruct H as (A & B). unfold lineT1. cbn [lineG]. rewrite A. exact (orT_new _ _ _ _ B). Qed.
(* fast form of the whole *)
Definition lift1q (N:nat) (r:lin3ex6u_base.LineLevel) : bool := lin3ya0_z_xh0_fastgen.q_exeb_level_bandT (level N) (lQ r) &&&
 (if (lin3exe_level.stepL r &&& lin3xs6_z_ex6u_base.classT N r &&& lin3w48_c_y01g_num.sizeT (lin3ex6u_base.slotE (lin3ex6u_base.lS r)) N (N-3) (lQ r) (lin3ex6u_base.endZ r) (lin3ex6u_base.startZ r) &&& lin3ya0_z_xg8_line.q_ex6u_level_rootsT N r &&& lin3ya0_z_xg8_line.q_ex6u_fast_tableF N r) then true else
 (lin3exe_level.stepL r &&& lin3xs6_z_ex6u_base.classT N r &&& lin3w48_c_y01g_num.sizeT (lin3ex6u_base.slotE (lin3ex6u_base.lS r)) N (N-3) (lQ r) (lin3ex6u_base.endZ r) (lin3ex6u_base.startZ r) &&& lin3ya0_z_xh0_fastgen.q_exe_zero_rootsZ N r &&& lin3ya0_z_xg8_line.q_ex6u_fast_tableF N r)).
Theorem lift1_eq N r : lift1q N r=lineT1 N (Line r).
Proof.
 unfold lift1q,lineT1. cbn [lineG]. unfold orT,lin3ya0_z_exe_level.liftBase,lin3ya0_z_exe_zero.zeroBase.
 rewrite lin3ya0_z_xh0_fastgen.q_exeb_level_bandT_ok,lin3ya0_z_xg8_line.q_ex6u_level_rootsT_ok,lin3ya0_z_xh0_fastgen.q_exe_zero_rootsZ_ok,!lin3ya0_z_xg8_line.q_ex6u_fast_tableF_ok.
 unfold lin3ya0_z_ex6u_fast.tableF,lin3ya0_z_ex6u_base.tableT. rewrite !lin3ya0_z_ex6u_fast.rows_l. reflexivity.
Qed.
Definition lineTq (N:nat) (t:anyLine) : bool := match t with Line r => if lin3ya3_z_xu1_pass.lineProdMF N r then true else lift1q N r | _ => false end.
Theorem lineT_eq N t : lineTq N t=lineT N t.
Proof. destruct t as [r|r];cbn [lineTq];[rewrite lin3ya3_z_xu1_pass.line_prodM_eq,lift1_eq|];reflexivity. Qed.
End WidthS.
