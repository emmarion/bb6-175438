From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_upper lin3e229_hit lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_threshold lin3e299_loose lin3e42_fast lin3e525_tick lin3e626_kind lin3e630_loss lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_threshold lin3e299_loose lin3e42_fast lin3e525_tick lin3e630_loss lin3e626_kind lin3e227_upper lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.bill tollL save.
Lemma loose_lower P p v a b x g :
 let C:=Pnx P in let q:=S C in let gf:=save P (N.of_nat v) a b in
 RegA P -> (20<=p)%nat -> payBand p q v ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 C<=further P x g gf-tollL C.
Proof.
 intros C q gf R L [Y B] A J D T H V.
 assert (W:64*p4 q<=p4 (p+q)).
 { pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as F.
   rewrite p4plus in F. change (p4 3) with 64 in F. exact F. }
 pose proof (four_pos q).
 pose proof (strict_loss P (N.of_nat v) a b R ltac:(lia) A J D T) as Z0.
 fold gf in Z0. rewrite p4plus in Z0.
 pose proof (lin3e274_return.next_scale P) as E. fold C q in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C q in F.
 pose proof (toll_room C (proj2 (proj2 R))) as S0. fold q in S0.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 pose proof (compare_p4 C q ltac:(unfold q;lia)). unfold further. lia.
Qed.
