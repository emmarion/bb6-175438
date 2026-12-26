From L3 Require lin3e197_dash lin3e201_apply lin3e20_zone lin3e219_path lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_space lin3e226_train lin3e230_fire lin3e35_kap.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e201_apply lin3e20_zone lin3e35_kap lin3e219_path lin3e197_dash lin3e224_cross lin3e226_train lin3e225_path.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma open_sizes n :
 7+(upperP (level n)+upperP (level n))<=exitSize n /\ exitSize n+3<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
