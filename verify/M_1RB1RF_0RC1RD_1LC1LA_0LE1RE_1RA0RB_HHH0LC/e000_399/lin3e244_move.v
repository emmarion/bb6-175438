From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e27_merge lin3e30_carry lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e39_inst lin3e227_upper lin3e228_free lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e38_lvl lin3e243_place lin3e243_return lin3e243_affine lin3e243_range lin3e244_cap lin3e38_inv lin3e40_chk.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition advance3 ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=front3 ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,topSix ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=even4 ka in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma open_zone ka d st X :
 hasSpace st -> capS lam3 (kap3K ka) (M3K ka) d (rsOf st) ->
 upP (front3 ka) lam3 (kap3K ka) (M3K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,advance3 ka d st,[]).
Proof.
 intros H C. assert (E:capSb lam3 (kap3K ka) (M3K ka) d (rsOf st)=true)
   by (apply Z.leb_le;exact C).
 destruct st as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb lam3 (kap3K ka) (M3K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Theorem next_zone ka r h n st :
 let d:=shift3 ka n r in let st':=advance3 ka d st in
 (3<=ka)%nat -> series3 ka r h -> (S n<=h)%nat -> (length (rsOf st)+n<=h)%nat ->
 aligned3 ka d st -> hasSpace st ->
 aligned3 ka (shift3 ka (S n) r) st' /\
 carries3 ka d (zone3 ka st) (zone3 ka st').
Proof.
 intros d st' K F J L A H.
 pose proof (lvg3_K ka K) as V. change (PL ka 2) with (front3 ka) in V.
 pose proof (series_cap ka r h n (rsOf st) F L) as C.
 assert (U:forall X:N,
   AscV (front3 ka) (Z.of_N X) d (zone3 ka st) X (zone3 ka st') /\
   pre3 ka st' /\ match rsOf st' with []=>True | x::_=>x=d end).
 { intro X. exact (upPG_ok _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      V ltac:(intros;discriminate) _ _ _ _ _ _ _
      (open_zone ka d st X H C) A). }
 destruct (U 0%N) as (_ & B & M).
 split;[exact (align3 ka d st' (F _ J) B M)|intro X;exact (proj1 (U X))].
Qed.
