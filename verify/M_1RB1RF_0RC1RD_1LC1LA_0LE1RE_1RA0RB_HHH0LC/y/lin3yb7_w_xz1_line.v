(* lin3yb7_w_xz1_line, by hand (stage lin3xz1): THE PREMISES OF THE ONE-SHORT ROW LAWS FROM THE FACTS OF A LINE ROW, AT SMALL DATES TOO.
     line_premises : sizes, rectangle, rapid, lined up, compatible (all in lin3yb7_w_yb1_kindA.rowFacts) and lin3xy9_clock.readyAt k (S i) u in place of 8 k + 400 <= h  ->
       RegA, plainRow, 0 <= dkap, readyRow d r (S i) u (S u) (with `durable`), the early prices, clearOK at S u: every premise of missDate, farDate, plainDate, lowEdge, bandRow that is not a price, a window or adicAt.
   The early prices need no date bound at all.  No bound on u but readyAt; no cap, no test. *)
From L3 Require lin3xy9_clock lin3yb7_w_xy2_lean lin3i37_row lin3e735_plain lin3i43_rows lin3e305_room lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3e729_row lin3e725_tag lin3e722_price lin3e570_row lin3e42_fast lin3f56_lean.
From L3 Require lin3x17_row lin3e318_three lin3e695_drop lin3e579_class lin3e39_inst lin3e38_lvl lin3e41_tow lin3e664_prefix.
From Coq Require Import Arith Lia ZArith.
Local Open Scope nat_scope.
Theorem line_premises k i d W xs u : 7<=k -> S i<=k -> lin3e41_tow.dlam d=lin3e39_inst.lamT (S i) -> lin3e41_tow.dkap d=lin3e39_inst.kapT k (S i) -> lin3e41_tow.dP d=lin3e38_lvl.PL k (S (S i)) ->
 lin3x17_row.rowRect d W xs (u-1) ((u-1)/2) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d -> lin3e41_tow.dh d<=4*k+20 -> lin3xy9_clock.readyAt k (S i) u ->
 let r:=xs 0 in lin3e42_fast.RegA (lin3e41_tow.dP d) /\ lin3e725_tag.plainRow d r /\ (0<=lin3e41_tow.dkap d)%Z /\ lin3e729_row.readyRow d r (S i) u (S u) /\
 (forall a,1<=a<u -> lin3e722_price.earlyPrice (lin3e41_tow.dP d) (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S u).
Proof.
 intros K I El Ek Ep R Ra Li Co Dh Rd r. pose proof (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ R) as Vi.
 assert (P4:lin3e41_tow.dP d mod 4=0) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall v,((lin3e41_tow.dlam d*v+lin3e41_tow.dkap d) mod 4=3)%Z) by (intro v;rewrite El,Ek;exact (lin3e735_plain.tier_residue k (S i) K v)).
 pose proof (conj Vi (conj P4 Rs):lin3e725_tag.plainRow d r) as Pl.
 pose proof (lin3i37_row.marked_age d r u (S i) (proj1 Vi) Co El (lin3xy9_clock.ready_age k (S i) u _ Dh Rd)) as Mk.
 split;[exact (proj1 (proj2 R))|]. split;[exact Pl|]. split;[rewrite Ek;exact (lin3e305_room.kap_all k (S i) ltac:(lia))|].
 split;[intros _;exact (conj Vi (conj El (conj Ra (conj (lin3i37_row.durable_marked d r u (proj1 Vi) (proj1 Li) Mk) (conj Li Mk)))))|]. split.
 - intros a A. assert (E:a<=u-1) by lia. exact (lin3ex6u_c_i41_prices.rect_early d W xs _ _ R Rs P4 a (proj1 A) E (Nat.Div0.div_le_mono _ _ 2 E)).
 - exact (proj1 (lin3xy9_clock.ready_lean d r k (S i) (S u) K I Ep El Ek Pl Ra (lin3xy9_clock.ready_up k (S i) u (S u) ltac:(lia) Rd))).
Qed.
