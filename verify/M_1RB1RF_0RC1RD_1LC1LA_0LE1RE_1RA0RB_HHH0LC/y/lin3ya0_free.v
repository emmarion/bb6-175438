(* lin3ya0_free: THE ONE BASE CHECKER, by hand (stage lin3ya0).  No level cap; the number width w (bits) is an argument.  A generalization: no level, no step bound.
   freeR n0 z t : pinch, fold, child (n0 = level-5, z = level-7), the branches of lin3xs3_reg.allR9;   freeL N t : line (N = level-4), the branches of lin3xm9_wide.allL4.
   The width is the class argument: @freeR (W 1116) n0 z t.  Table types are the old ones.
   regSoundF / kidSoundF / lineSoundF: what a branch over these checkers must satisfy.  A child ends in, and a line starts from, the ORIGINAL lin3x32_frame.lineEntry, so a level of these checkers and one of the old checkers follow each other in either order.
   A child law over the lin3xs6_z files ends in lin3xs6_z_x32_frame.lineEntry: seam_old turns it into the original, at every level. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3r_rules lin3e221_loop lin3xh0_reg.
From L3 Require Export lin3ya0_width.
From L3 Require lin3i22_rear lin3v05_end lin3xm8_reg lin3xh0_line lin3x32_frame lin3v23_chain lin3f85_top lin3f10_guard lin3xs6_rel lin3xs6_z_x32_frame lin3xs6_z_v23_chain lin3xs6_z_f85_top lin3xs6_z_f10_guard lin3xs6_z_e714_reserve lin3ya0_z_xm8_reg lin3ya0_z_xs3_reg lin3ya0_z_xs3_fast lin3ya0_z_xm9_wide lin3ya0_z_xm9_fast.
Local Open Scope nat_scope.
Definition entryF (n0 z:nat) (src:Q*tape) : Prop := lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src.
Definition regSoundF (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> old n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ entryF (S n0) (S z) dst.
Definition kidSoundF (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> old n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Definition lineSoundF (old:nat->lin3xh0_line.anyLine->bool) : Prop := forall N t (src dst0:Q*tape),c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> old N t=true ->
 exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
(* any reserve gives the original margin at 2^30, and the original entry asks no more *)
Theorem seam_old n z dst : lin3xs6_z_x32_frame.lineEntry n z dst -> lin3x32_frame.lineEntry n z dst.
Proof.
 intros (lowa & lowb & hh & rc & cb & Out & Hand). exists lowa,lowb,hh,rc,cb. split;[|exact Hand].
 destruct Out as (G & gd & len & st & r & X & kd & hd & y & b & A1 & A2 & A3 & A4 & A5 & (R & _) & HX & Mg & HP).
 exists G,gd,len,st,(1073741824%Z). exists X. exists kd,hd,y,b. split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|]. split;[exact A5|].
 split;[split;discriminate|]. split;[exact HX|]. split;[exact (lin3xs6_rel.marginF_cap r X kd hd y b st R Mg)|]. exact HP.
Qed.
Definition kidSoundN (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> old n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Theorem kid_seam old : kidSoundN old -> kidSoundF old.
Proof. intros H n0 z t src St En T M. destruct (H n0 z t src St En T M) as (d & R & E). exists d. split;[exact R|exact (seam_old _ _ _ E)]. Qed.
Section Any.
Context {w:Width}.
Definition freeR : nat->nat->anyLevel->bool := lin3ya0_z_xs3_reg.allR9.
Definition freeL : nat->lin3xh0_line.anyLine->bool := lin3ya0_z_xm9_wide.allL4.
Theorem freeR_reg : regSoundF freeR. Proof. exact lin3ya0_z_xs3_reg.all_levelR9. Qed.
Theorem freeR_kid : kidSoundF freeR. Proof. exact (kid_seam _ lin3ya0_z_xs3_reg.all_lineR9). Qed.
Theorem freeL_line : lineSoundF freeL. Proof. exact lin3ya0_z_xm9_wide.all_levelL4. Qed.
(* fast forms, equal for all arguments and widths *)
Definition freeRq : nat->nat->anyLevel->bool := lin3ya0_z_xs3_fast.allR9q.
Definition freeLq : nat->lin3xh0_line.anyLine->bool := lin3ya0_z_xm9_fast.allL4q.
Theorem freeR_eq n0 z t : freeRq n0 z t=freeR n0 z t. Proof. exact (lin3ya0_z_xs3_fast.allR9_eq n0 z t). Qed.
Theorem freeL_eq N t : freeLq N t=freeL N t. Proof. exact (lin3ya0_z_xm9_fast.allL4_eq N t). Qed.
Theorem freeR_by n0 z t : freeRq n0 z t=true -> freeR n0 z t=true. Proof. rewrite freeR_eq. exact (fun H=>H). Qed.
Theorem freeL_by N t : freeLq N t=true -> freeL N t=true. Proof. rewrite freeL_eq. exact (fun H=>H). Qed.
(* A NEW BRANCH, once for all: any boolean `new` on tables with its own soundness goes in front of any sound checker; no combinator has to be written again *)
Definition orR (new old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool := if new n0 z t then true else old n0 z t.
Definition orL (new old:nat->lin3xh0_line.anyLine->bool) (N:nat) (t:lin3xh0_line.anyLine) : bool := if new N t then true else old N t.
Theorem orR_reg new old : regSoundF new -> regSoundF old -> regSoundF (orR new old).
Proof. intros A B n0 z t src St En H M. unfold orR in H. destruct (new n0 z t) eqn:E;[exact (A n0 z t src St En E M)|exact (B n0 z t src St En H M)]. Qed.
Theorem orR_kid new old : kidSoundF new -> kidSoundF old -> kidSoundF (orR new old).
Proof. intros A B n0 z t src St En H M. unfold orR in H. destruct (new n0 z t) eqn:E;[exact (A n0 z t src St En E M)|exact (B n0 z t src St En H M)]. Qed.
Theorem orL_line new old : lineSoundF new -> lineSoundF old -> lineSoundF (orL new old).
Proof. intros A B N t src dst0 St Run En H. unfold orL in H. destruct (new N t) eqn:E;[exact (A N t src dst0 St Run En E)|exact (B N t src dst0 St Run En H)]. Qed.
Theorem orR_keep new old n0 z t : old n0 z t=true -> orR new old n0 z t=true.
Proof. intro H. unfold orR. destruct (new n0 z t);[reflexivity|exact H]. Qed.
Theorem orR_new new old n0 z t : new n0 z t=true -> orR new old n0 z t=true. Proof. intro H. unfold orR. rewrite H. reflexivity. Qed.
Theorem orL_keep new old N t : old N t=true -> orL new old N t=true.
Proof. intro H. unfold orL. destruct (new N t);[reflexivity|exact H]. Qed.
Theorem orL_new new old N t : new N t=true -> orL new old N t=true. Proof. intro H. unfold orL. rewrite H. reflexivity. Qed.
End Any.
