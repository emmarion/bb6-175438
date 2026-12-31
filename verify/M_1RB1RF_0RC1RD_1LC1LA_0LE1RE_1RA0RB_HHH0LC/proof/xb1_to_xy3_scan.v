(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e39_to_w48_pow e556_to_i44_tape
 e318_to_i23_rows e445_to_i49_final e623_to_w03_size e702_to_xd9_head e768_to_ya5_kstop e772_bounds_to_bounds f80_to_xv9_deep.
From L3 Require lin3e105_skel lin3e93_sweep.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xv7_slot.
(* The last date of a block may be unpaid: up to 15 A=352 X its call is made
   like any other. The gap that comes back is large enough for the next three
   visits, and its residue is that of every such gap. *)
Import lin3e20_zone lin3e42_fast lin3e257_div lin3e271_full lin3e722_price lin3e105_skel lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 lin3e671_law.rootDateO.
Theorem edge_gap P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let G:=lin3e525_tick.returnGap P x (train_cost P b c) in rN G=3%nat /\ 4096*(p4 P*p4 P)<=Z.of_N G<=64*p4 (Pnx P).
Proof.
 intros R M B C X0 S0 W G. destruct (token_line P b c x R M B C ltac:(lia) S0) as (Gb & Gm & _ & L).
 pose proof (proj1 (proj1 R)) as Big. pose proof (Z.mul_nonneg_nonneg _ _ (lin3f27_link.p4_nonneg P) (lin3f27_link.p4_nonneg P)). specialize (L ltac:(lia)).
 assert (E:Z.of_N G=token P x (train_cost P b c)-2) by (unfold G,lin3e525_tick.returnGap;lia). split;[|lia].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite E. exact Gm.
Qed.
Local Open Scope nat_scope.
Import lin3e41_tow lin3e570_row lin3e570_slots.
Local Opaque rowPrice.
Theorem last_call d r t : let P:=dP d in let x:=rowPrice d r (t+3) in
 RegA P -> lin3e725_tag.plainRow d r -> lin3e665_align.durable d r (t+3) -> (forall v,1<=v<t+3 -> rowFund d r v) -> 1<=t ->
 (15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P)%Z ->
 lin3e583_lift.fourCalls d r t /\ rN (keptAt d r t)=3 /\ (4096*(p4 P*p4 P)<=Z.of_N (keptAt d r t)<=64*p4 (Pnx P))%Z.
Proof.
 intros P x R Pl Du F T Ch. pose proof (lin3e729_row.price_nonneg d r (t+3) (proj1 Pl)) as X0.
 assert (Gap:rN (keptAt d r t)=3 /\ (4096*(p4 P*p4 P)<=Z.of_N (keptAt d r t)<=64*p4 (Pnx P))%Z).
 { apply (edge_gap P _ _ x R (proj1 (proj2 Pl)));[apply (lin3i12_fee.basic_early d r (t+3) _ Pl F);lia..|exact X0| |exact Ch].
   exact (lin3e725_tag.plain_digit d r (t+3) ((t+3)/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le (t+3) 2);lia)). }
 split;[|exact Gap]. split;[intros v V;apply F;lia|].
 split;[exact (lin3xw4_visit.short_scan d r (t+3) (proj1 Pl) Du (lin3e774_inside.train_cap _ _ (proj1 R) (conj X0 Ch)))|].
 split;[exact Ch|]. split;[|exact (proj1 (proj2 Gap))].
 exact (lin3xx7_slot.wide_slot d r t (t+3) R (proj1 (proj2 (proj2 (proj1 Pl)))) eq_refl F Ch).
Qed.
End lin3xv7_slot.
