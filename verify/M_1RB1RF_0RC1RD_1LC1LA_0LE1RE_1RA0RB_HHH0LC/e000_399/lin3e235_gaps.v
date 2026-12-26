From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e9_unit lin3e9_inv lin3e223_place lin3e34_tr lin3e227_upper lin3e38_up lin3e9_ret lin3e30_lv2 lin3e11_inv lin3e230_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition refresh ka d rs a : lst :=
 (removelast (newLv (KR (upperP ka)) d rs),(a-2)%N,None,None).
Lemma gaps_reset ka d rs u x Bs a Rt :
 labelsU ka d rs u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 denZ (upperP ka) (zone ka (refresh ka d rs a)) Rt.
Proof.
 intros E. unfold labelsU in E. cbv zeta in E.
 set (P:=upperP ka) in *.
 set (ys:=removelast (newLv (KR P) d rs)) in *.
 assert (J:map Z.of_N (rev Bs)++[Z.of_N a]=Z.of_N (bigToken u x)::
   (map (fun v=>(KR P+6-3*v)%Z) ys++[Z.of_N a])) by (rewrite E;reflexivity).
 destruct (newGs_vals Bs a _ _ J) as (A & B).
 apply N2Z.inj in A.
 rewrite gapsR_new,A,B,map_app,map_map. cbn [map].
 assert (D:map (fun v=>Z.to_N (KR P+6-3*v-2)) ys=gapsOf P ys).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite D. replace (Z.to_N (Z.of_N a-2)) with (a-2)%N by lia.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
