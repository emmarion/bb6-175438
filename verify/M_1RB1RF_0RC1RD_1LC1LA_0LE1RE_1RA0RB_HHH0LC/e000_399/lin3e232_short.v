From L3 Require lin3e221_loop lin3e223_place lin3e224_guard lin3e226_space lin3e227_upper lin3e228_free lin3e229_facts lin3e230_cost lin3e230_fire lin3e230_tight lin3e232_upper lin3e34_tr lin3e38_fin lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e224_guard lin3e38_fin lin3e226_space lin3e34_tr lin3e227_upper lin3e228_free lin3e229_facts lin3e230_cost lin3e230_tight lin3e230_fire lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tooShort ka (st:lst) :=
 match st with (_,_,_,Some gf) => 2*thirdGap (upperP ka) gf<p4 (third ka)
 | _ => False end.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix thirdGap.
Theorem two_short n y a r s :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 Z.of_nat y<=16*p4 (exitSize n) -> upperOK ka a -> UpPre ka r st -> fits ka r st ->
 tooShort ka (putL ka s (putL ka r st)).
Proof.
 intros ka st Y (_ & _ & (_ & X) & _) H F.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (proj1 (high_last ka r st K H F)) as (_ & V & _).
 pose proof (lvk2_K ka K) as A.
 destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 assert (B:4*a<=4^Z.of_nat (upperP ka)) by (clear - X D;lia).
 pose proof (frozen_upper _ y _ _ K B V) as M. cbv zeta in M.
 pose proof (separate n) as E. cbv zeta in E. fold ka in E.
 change (2*thirdGap (upperP ka) (frozen (upperP ka) y a (highLast ka r st))<p4 (third ka)).
 clear - M E Y. lia.
Qed.
