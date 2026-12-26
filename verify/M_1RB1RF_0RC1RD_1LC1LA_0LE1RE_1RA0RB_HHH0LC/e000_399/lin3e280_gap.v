From BusyCoq Require BB62 Helper.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e276_enter lin3e258_forecast lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_gate lin3e257_budget lin3e276_trail lin3e9_inv lin3e20_zone lin3e30_lv2 lin3e34_tr lin3e9_ret lin3e223_place lin3e261_pay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition restored P r rs a Rt :=
 let ys:=removelast (newL P r rs) in
 runsZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt.
Lemma restore_row P d rs u x Bs a Rt :
 left_labels P rs d u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 den (restored P d rs a Rt) 0inf.
Proof.
 intros E. unfold left_labels in E.
 set (ys:=removelast (newL P d rs)) in *.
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
Definition coin d r s := Z.to_N (payment d r (brief s)).
Fixpoint rebuild ds ss r a Rt {struct ds} :=
 match ds,ss with
 | d::t,s::u=>
   let R:=rebuild t u (forecast d r (brief s)) a Rt in
   let tag:=match t with []=>a | _::_=>coin d r s end in
   restored (dP d) r (rsOf s) tag R
 | _,_ => Rt
 end.
Local Opaque outR.
Lemma child_coin d r rs G g gf u m :
 let s:lst:=(rs,G,Some g,Some gf) in
 measured_child (dP d) (outR d r (length rs)) g u m ->
 bigToken u m=coin d r s.
Proof.
 intros s (_ & _ & H).
 change (Z.of_N (bigToken u m)=payment d r (brief s)) in H.
 unfold coin. rewrite <-H. symmetry. apply N2Z.id.
Qed.
