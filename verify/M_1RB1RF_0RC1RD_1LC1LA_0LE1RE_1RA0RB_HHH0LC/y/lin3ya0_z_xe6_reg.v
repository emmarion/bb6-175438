(* lin3ya0_z_xe6_reg: lin3xe6_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xe6_ap lin3ya0_z_xe6_ap lin3xe6_odd lin3ya0_z_xe6_odd lin3xe6_wide lin3xs6_z_xe6_wide lin3ya0_z_xe6_wide lin3xd7_root lin3ya0_z_xd7_root lin3w54_wfast lin3ya0_z_w54_wfast lin3w54_wlevel lin3ya0_z_w54_wlevel lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3e668_law lin3e671_law lin3e699_guard lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe6_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Definition rowLA (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 frontT U4 us z &&& (match gW r with Odd2 => lin3ya0_z_xe6_odd.oddAF k X F U2 | Low2 => lin3ya0_z_w54_wfast.evenRowE k (direct k X 0) U2 (F+1)%Z X | _ => false end) &&& restF k z X U2 U3 U4 us.
Lemma rowLA_ok k z r : 7<=k -> Z.of_nat (finalK k)=callZ r -> rowLA k z r=true ->
 lin3w48_c_w12_level.fronts (row 2 r) (above z r) z=lin3f27_link.F1 /\ (exists f2,lin3ya0_z_xd7_root.lowRow k (row 0 r) f2) /\
 lin3ya0_z_w48_c_w17_rest.restT k z (scaleT k) (row 0 r) (row 1 r) (row 2 r) (above z r)=true.
Proof.
 intros K EF Rw. pose proof (scale_ok k) as EX.
 unfold rowLA in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Rw & Rs). apply both in Rw. destruct Rw as (Fr & Rw). apply front_ok in Fr. rewrite rest_eq in Rs.
 split;[exact Fr|]. split;[|exact Rs]. destruct (gW r);try discriminate Rw.
 - rewrite lin3ya0_z_xe6_odd.oddA_eq in Rw. eexists. exact (lin3ya0_z_xe6_odd.low_oddA k _ _ _ K EX EF Rw).
 - rewrite lin3ya0_z_w54_wfast.evenRow_e in Rw. eexists. exact (lin3ya0_z_xd7_root.low_even2 k _ _ _ K EX EF Rw).
Qed.
Definition wideLowT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 2 &&& (match gS r with Wide => true | _ => false end) &&& (match gR r with First | FirstOdd => true | _ => false end) &&&
 sizeT k z r &&& stopT k Wide (gQ r) &&& rootT k (gR r) (gC r) &&& rowLA k z r.
Theorem wide_low_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> wideLowT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold wideLowT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (H & Sz). apply both in H. destruct H as (H & B). apply both in H. destruct H as (M4 & _).
 apply Nat.eqb_eq in M4.
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k Wide (gQ r) K St) as (_ & W). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
 destruct (rowLA_ok k z r K EF Rw) as (Fr & (f2 & Lw) & Rs).
 assert (First':lin3e695_law.rootFirst k (rootDate k)) by (destruct (gR r);try discriminate B;exact RP).
 exact (lin3ya0_z_xe6_wide.pinch_wide_low n0 z src _ _ _ _ _ f2 Sz M4 A5 (cap_ok z A4) P W First' Big (scale_ok k) Lw Rs Fr Start Nx).
Qed.
End WidthS.
