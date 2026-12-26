From L3 Require lin3e223_place lin3e257_forget lin3e257_gate lin3e257_measured lin3e259_index lin3e288_reserve lin3e42_fast lin3e504_hist lin3e525_tick lin3e548_cut lin3e549_second lin3e551_gap lin3e668_law lin3e720_land lin3e722_price lin3e724_origin lin3f27_link lin3f54_fee lin3i20_kinds lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law lin3e257_forget lin3e257_gate lin3e42_fast lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index.
Local Open Scope nat_scope.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma slots_one k C : 12<=C -> C mod 4=1 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,sixGap (upperP k),
   Some (hold (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)),None).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 1 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None))).
 unfold moveR. cbn [fst snd]. reflexivity.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Theorem root_slots_one k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FV,3).
Proof.
 intros K F L M. rewrite (slots_one k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u K F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee (upperP k) _ _ (proj1 R) T X0 X1) as [(Fl & Fu & Fr) Big].
 pose proof (lin3f27_link.p4_nonneg (upperP k)) as N0.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. split;[lia|exact Fu].
 - cbn [lin3i42_link.botG fst snd]. rewrite Fr. reflexivity.
Qed.
