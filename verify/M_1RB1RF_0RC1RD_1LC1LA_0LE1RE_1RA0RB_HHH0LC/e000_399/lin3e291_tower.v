From L3 Require lin3e221_loop lin3e236_fresh lin3e237_affine lin3e243_affine lin3e254_loop lin3e255_base lin3e256_join lin3e257_measured lin3e262_seed lin3e291_join lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e237_affine lin3e243_affine lin3e236_fresh lin3e262_seed lin3e256_join lin3e254_loop lin3e255_base lin3e291_join.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rows4 ka w t a j e :=
 [lowD ka w;middle ka t;d4K ka a j e].
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi lin3e39_link.kapN lin3e27_geo.lamNext lin3e39_link.phiG lin3e39_link.EXG lin3e27_geo.vL lin3e227_relay.balanceAt.
Theorem from_stack4 n N k i t m l Rt r h u rs y v H b st c w w' a j e :
 let ka:=level n in
 u<=h -> b<=H ->
 Stack4 n N k i t m l Rt r h u rs y v H b st c ->
 exists xs z, length xs=m /\
 TowerAt n N k i t l Rt (rows4 ka w w' a j e) [freshL xs z;freshL rs y;st] c.
Proof.
 intros ka E J (S4 & A4 & Ne & _ & Sync & _ & S3 & A3 & xs & g & Len & X & _ & F & B & L).
 fold ka in A3,A4,S3,S4,F,B,L,Sync.
 pose proof (fresh_middle ka w' rs y _ st Ne (proj1 A3) Sync (S4 b J) A4) as Top.
 set (z:=N.to_nat g) in *.
 assert (Eq:(15*shift3 ka u r=signed3 ka (last xs 0%Z) (Z.of_nat (z-2)))%Z).
 { replace (Z.of_nat (z-2)) with (Z.of_N (N.of_nat (z-2))) in B |- * by lia.
   exact (fresh_equation (lowD ka w) (last xs 0%Z) (N.of_nat (z-2)) _ B). }
 pose proof (ready_link ka w xs z _ (freshL rs y) X (proj1 (proj1 L)) (proj1 A3) F Eq
   A3 (proj2 (proj2 (proj1 (S3 u E))))) as Low.
 exists xs,z. split;[exact Len|]. split.
 - exact (conj (proj1 Low) (conj (proj1 (proj2 Low)) Top)).
 - exact L.
Qed.
