From BusyCoq Require BB62.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e27_merge lin3e9_unit lin3e9_inv lin3m2_ahalf lin3e223_place lin3e223_cycle lin3e224_guard lin3e224_cross lin3e38_fin lin3e224_class lin3e34_tr lin3e38_inv lin3e227_relay lin3e30_carry lin3e38_k2 lin3e227_upper lin3e228_capacity lin3e27_geo lin3e38_up.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hasSpace (st:lst) :=
 match st with (_,_,Some _,Some _) => False | _ => True end.
Definition putL ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=upperP ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,bigSix ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma easy_output ka d st X :
 hasSpace st -> capSb lam2 (kap2K ka) (M2K ka) d (rsOf st)=true ->
 upP (upperP ka) lam2 (kap2K ka) (M2K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,putL ka d st,[]).
Proof.
 destruct st as [[[rs G] [g|]] [b|]];intros H E;[contradiction|..].
 all: change (capSb lam2 (kap2K ka) (M2K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Definition advance ka i t st := putL ka (balanceAt ka i t) st.
Definition Aligned ka i t st := UpPre ka (balanceAt ka i t) st.
Lemma next_value ka i t : (3<=ka)%nat -> gates ka i t ->
 balanceAt ka (nextEight i) (twoExtra t)=lam2*balanceAt ka i t+kap2K ka.
Proof.
 intros K H. unfold balanceAt,nextEight,twoExtra.
 rewrite (cycle_shift _ _ _ K H). apply affine_next.
Qed.
Lemma align_next ka i t st : (3<=ka)%nat -> gates ka i t ->
 checkAt ka (nextEight i) (twoExtra t) ->
 UpInv ka st ->
 (match rsOf st with []=>True | x::_=>x=balanceAt ka i t end) ->
 Aligned ka (nextEight i) (twoExtra t) st.
Proof.
 intros K G (T & M & E) U H.
 destruct (upper_guard _ _ _ K T M E) as (C & L & _ & V).
 split;[exact U|]. unfold First. split;[exact C|]. split;[exact L|].
 destruct (rsOf st) as [|x xs];[exact V|]. rewrite H. exact (next_value _ _ _ K G).
Qed.
Theorem upper_free ka i t st j :
 (3<=ka)%nat -> Aligned ka i t st -> hasSpace st ->
 (length (rsOf st)<=17*j)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 checkAt ka (nextEight i) (twoExtra t) ->
 let st':=advance ka i t st in
 Aligned ka (nextEight i) (twoExtra t) st' /\
 upperStep ka i t (zone ka st) (zone ka st').
Proof.
 intros K P S0' L W T st'.
 pose proof (capacity_guard _ _ _ _ _ K L W) as C.
 assert (U:forall X:N,
   AscV (upperP ka) (Z.of_N X) (balanceAt ka i t) (zone ka st) X (zone ka st') /\
   UpInv ka st' /\ match rsOf st' with []=>True | x::_=>x=balanceAt ka i t end).
 { intro X. exact (upP_ok _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      (lvk2_K ka K) ltac:(intros;discriminate) _ _ _ _ _ _ _
      (easy_output ka (balanceAt ka i t) st X S0' C) P). }
 destruct (U 0%N) as (_ & V & H).
 pose proof (W 0%nat ltac:(lia)) as G. rewrite !Nat.add_0_r in G.
 split;[exact (align_next _ _ _ _ K (proj1 G) T V H)|].
 intros s m _. exact (proj1 (U (bigToken s m))).
Qed.
