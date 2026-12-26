From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_child lin3e222_pair lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e30_carry lin3e360_open lin3e486_front lin3e494_front lin3e500_amount lin3e500_join lin3e500_rise lin3e500_up lin3e506_cycle lin3e506_move lin3e506_walk lin3e92_inv lin3e9_unit lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e221_loop lin3e137_cnt lin3e506_move lin3e500_amount lin3e500_rise lin3e500_join lin3e222_child lin3e224_rear lin3e360_open.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e506_cycle.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e494_front.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
From L3 Require Import lin3e506_walk lin3e223_token lin3e486_front lin3e500_up lin3e213_pair lin3e92_inv.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K upperP.
Local Open Scope Z_scope.
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e222_pair.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition young n Fb i t r c :=
 let ka:=level n in let b:=i+8 in let u:=S (S t) in let g:=lin3e500_amount.saved_gap ka i t in
 amount_ok ka b u /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanceAt ka i t /\
 c=ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) s m g r.
Theorem young_move n Fb src i t z z' R :
 let ka:=level n in let b:=i+8 in let u:=S (S t) in
 6<=ka -> 2*(2+t)+5<=i -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u ->
 young n Fb i t (denZ (upperP ka) z R) src ->
 (forall X:N, AscV (upperP ka) (Z.of_N X) (balanceAt ka i t) z X z') ->
 exists dst, src -[tm]->+ dst /\ young n Fb b u (denZ (upperP ka) z' R) dst /\
 exists a x, carryData ka b u a x.
Proof.
 intros ka b u K I J Count (Tr & Cy & d & H & Test) (A & s & m & C & V & Path) Asc.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 set (r:=denZ (upperP ka) z' R).
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by (unfold b,u in *;lia).
 pose proof (saved_exact ka b u s m K D C) as X.
 pose proof (Asc (bigToken s m)) as Y. rewrite X in Y at 2.
 replace (i+16) with (b+8) in Path by (unfold b;lia).
 rewrite (four_from n Fb b Count) in Path.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (stripe_asc ka (b+6) e L s m (lin3e500_amount.saved_gap ka i t) _ _ _ _ R
   K ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) (proj1 C) V Y) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l r (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (lin3e500_amount.saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) r K ltac:(lia)
   ltac:(unfold expOK,j,e;lia) ltac:(unfold j;lia) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 rewrite Path. eexists. split;[exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End))|].
 split;[|exists s,m;exact C].
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;lia) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 reflexivity.
Qed.
