(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e242_to_f44_endv e38_to_e239_charge b2_to_s3_walk d0_to_e18_cycle e221_to_e308_gate e623_to_w03_size e768_to_ya5_kstop
 v20_to_ya5_stops xv5_to_yb1_mroot xy6_size_to_step f80_to_zh8_top e122_to_i44_rear e573_to_e601_four.
From L3 Require lin3e221_loop lin3r_rules.
From L3 Require Import x32_to_yb1_grow5.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ze1_cover.
(* From level four on a level takes one step, from its tenth visit to that of the next level.
   The child has its own theorem (step_child below), since it also crosses the suffix. *)
Import lin3r_rules lin3e221_loop lin3xs4_stop.
(* The contact is behind the register. Its height there is that of the
   contact row plus the two registers of the pair. *)
Theorem level_contact c o n Tail src : let k:=level n in let T:=lin3e38_lvl.PL k (2+n) in kindOf c o k ->
 lin3e623_top.tenth o n Tail src ->
 exists R,lin3e626_kind.tailAt Tail R /\
  lin3xt6_route.reaches c (S n) (lin3zh8_top.past c T (lin3v19_hbot.baseH k T) (13*T)) (lin3b2_rle.den R) src.
Proof.
 intros k T Kind Ten.
 destruct (lin3ya5_stops.last_visit o n) as (j & Visit). fold k in Visit.
 destruct (route_of c o n Kind) as [RT].
 destruct (lin3yb1_own.route_room o n RT j (proj1 Visit)) as (Lo & Least & Most & Hi).
 assert (Up2:3*T+2*lin3e223_place.upperP k+8<=2*lin3v19_hbot.baseH k T).
 { pose proof (lin3v05_band.level_prices k n ltac:(unfold k,lin3e221_loop.level;lia)) as (_ & Big & _). fold T in Big.
   unfold lin3v19_hbot.baseH,lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK. lia. }
 destruct (lin3root_stop.over_contact c o n RT j Tail src Visit Lo (Nat.le_trans _ _ _ Up2 (Nat.mul_le_mono_l _ _ 2 Least)) Hi Most Ten) as (R & Tl & At).
 exists R. split;[exact Tl|]. exact (lin3xt6_route.reaches_weaken _ _ _ _ _ _ (fun s=>lin3zh8_top.past_wider _ _ _ _ _ _ s Least Most) At).
Qed.
(* A pinch, a fold and a line go on from there. The next level is not a line. *)
Theorem level_step o n src : kindOf true o (level n) ->
 lin3e623_top.tenth o n (lin3f49_tail.tailWidth n) src ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth false (S n) (lin3f49_tail.tailWidth (S n)) dst.
Proof.
 intros Kind Ten. destruct (level_contact true o n _ src Kind Ten) as (R & Tl & At).
 refine (lin3zh8_top.next_tenth (S n) _ _ R src _ (le_n _) Tl At).
 change (S (S n)) with (2+n). change (pred (level (S n))) with (level n). unfold lin3v19_hbot.baseH. clear. lia.
Qed.
End lin3ze1_cover.

Module lin3ya4_cover14.
(* The child crosses the contact like every other level, and then the
   suffix. The next level is a line. *)
Import lin3r_rules lin3e221_loop.
Theorem step_child n src : level n mod 4=0 -> lin3e623_top.tenth false n (lin3f49_tail.tailWidth n) src ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth true (S n) (lin3f49_tail.tailWidth (S n)) dst.
Proof.
 intros K4 Ten. destruct (lin3ze1_cover.level_contact false false n _ src (conj eq_refl K4) Ten) as (R & Tail & mid & Run & At).
 destruct (lin3xy6_step.child_end n R mid (proj1 (lin3i05_law.left_count false n 0 K4)) Tail At) as (dst & Go & Next).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) Next).
Qed.
End lin3ya4_cover14.
