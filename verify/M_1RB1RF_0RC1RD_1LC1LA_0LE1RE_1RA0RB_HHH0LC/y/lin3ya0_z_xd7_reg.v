(* lin3ya0_z_xd7_reg: lin3xd7_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3xs6_z_ex4_pass lin3xd7_root lin3ya0_z_xd7_root lin3w54_wfast lin3ya0_z_w54_wfast lin3w54_wlevel lin3ya0_z_w54_wlevel lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3e668_law lin3e671_law lin3e699_guard lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xd7_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Definition rowL (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 frontT U4 us z &&& (match gW r with Odd2 => oddF k X F U2 | Low2 => lin3ya0_z_w54_wfast.evenRowE k (direct k X 0) U2 (F+1)%Z X | _ => false end) &&& restF k z X U2 U3 U4 us.
Definition lowLevelT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 lin3ex4_pass.stopR k (gS r) &&& rootL r &&& sizeT k z r &&& stopT k (gS r) (gQ r) &&& rootT k (gR r) (gC r) &&& rowL k z r.
Theorem low_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> lowLevelT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold lowLevelT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (H & Sz). apply both in H. destruct H as (R & B).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 assert (Cq:rootDate k<=lin3e699_guard.lastTurn k) by (clear - V VQ A2;lia).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
 pose proof (cap_ok z A4) as Zb.
 unfold rowL in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Rw & Rs). apply both in Rw. destruct Rw as (Fr & Rw). apply front_ok in Fr. rewrite rest_eq in Rs.
 assert (Lw:exists f2,lin3ya0_z_xd7_root.lowRow k (row 0 r) f2).
 { destruct (gW r);try discriminate Rw.
   - rewrite odd_eq in Rw. eexists. exact (lin3ya0_z_xd7_root.low_odd k _ _ _ K EX EF Rw).
   - rewrite lin3ya0_z_w54_wfast.evenRow_e in Rw. eexists. exact (lin3ya0_z_xd7_root.low_even2 k _ _ _ K EX EF Rw). }
 destruct Lw as (f2 & Lw).
 destruct (lin3xs6_z_ex4_pass.stop_pass n0 z (gS r) Sz A5 P R SP) as (M & fr & qe & h & LP & Sp).
 unfold rootL in B. destruct (gR r);try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
 - exact (lin3ya0_z_xd7_root.first_low n0 z src _ _ _ _ _ M fr qe h Sz A5 Zb P Big EX Fr LP Sp Start Nx f2 Lw Rs RP Cq).
 - exact (lin3ya0_z_xd7_root.first_low n0 z src _ _ _ _ _ M fr qe h Sz A5 Zb P Big EX Fr LP Sp Start Nx f2 Lw Rs RP Cq).
 - exact (lin3ya0_z_xd7_root.void_low n0 z src _ _ _ _ _ M fr qe h Sz A5 Zb P Big EX Fr LP Sp Start Nx f2 Lw Rs RP).
Qed.
End WidthS.
