From L3 Require lin3e221_loop lin3e223_place lin3e227_relay lin3e229_test lin3e230_fire lin3e236_deposit lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e237_cycle lin3e237_meet lin3e238_guard lin3e244_cap lin3e255_tick lin3e256_join lin3e256_relay lin3e39_inst lin3e39_link lin3e41_fin lin3e41_tow lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_fire lin3e236_fresh lin3e236_deposit lin3e41_tow lin3e41_fin lin3e39_inst lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e223_place lin3e221_loop lin3e236_turns lin3e236_push lin3e237_amount lin3e237_affine lin3e237_cycle lin3e238_guard lin3e229_test lin3e244_cap lin3e256_join lin3e256_relay lin3e237_meet lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque signed3 balance3 synced tick TInv kap3K lam3 lin3e256_price.price_call balanceAt.
Lemma route32 n N k i t l rs y r st st' Rt mid w :
 let ka:=level n in let z:=triple ka i t rs y in
 let d:=balanceAt ka (thrice nextEight i) (thrice twoExtra t) in
 let xs:=after3 ka i t rs y in
 rs<>[] -> ready4 ka i t rs y -> passesU ka w d z ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r ->
 aligned3 ka r st -> allows3 ka r ->
 tick [d3K ka 0 0 0] r [st] [st'] ->
 linked3 ka N k i t l Rt rs y mid ->
 TInv (specs ka w) [freshL rs y;st] /\
 exists a, tick (specs ka w) d [z;st] [freshL xs (N.to_nat a);st'] /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 synced ka (last xs 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last xs 0%Z) (Z.of_nat (N.to_nat a-2))=scG lam3 (kap3K ka) r.
Proof.
 intros ka z d xs Ne H W Sync B A Guard Act
   (g & gf & u & x & Bs & rho & m & s & inc & E & _ & _ & _ & M & Y &
     (Eq & V & _ & T & Next) & _).
 fold z d in E,M.
 rewrite B in V. rewrite V in Eq,Next.
 split.
 - exact (ready_link ka w rs y r st Ne (proj1 (proj1 (proj1 H))) (proj1 A)
     Sync Eq A (proj2 (proj2 (proj1 Guard)))).
 - set (a:=deposit s m inc) in *. exists a.
   pose proof (cost_tick n w d z g gf rho m s inc r st st' E
      (proj2 (proj2 (proj2 (proj2 H)))) W ltac:(clear - Y;unfold ka in *;lia) M V Act) as C.
   assert (Q:resetAt ka d z a=freshL xs (N.to_nat a)).
   { unfold resetAt,freshL. replace (N.of_nat (N.to_nat a-2)) with (a-2)%N by lia. reflexivity. }
   fold ka a in C. rewrite Q in C. split;[exact C|].
   pose proof (deposit_room n _ _ _ _ _ _ (proj1 M)) as P.
   unfold passesU in W. rewrite E in W,P. split;[exact (proj1 (P (proj1 (proj2 W))))|].
   assert (L:last xs 0%Z=next3 ka (last rs 0%Z))
     by exact (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne H)).
   replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by (unfold a,deposit,bigToken;lia).
   rewrite L. exact (conj T (Next Sync)).
Qed.
