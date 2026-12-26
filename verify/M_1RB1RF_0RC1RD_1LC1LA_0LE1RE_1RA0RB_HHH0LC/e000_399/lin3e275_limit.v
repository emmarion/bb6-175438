From L3 Require lin3e223_place lin3e230_cost lin3e230_tight lin3e236_deposit lin3e236_fresh lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e246_frozen lin3e251_deposit lin3e251_loaded lin3e251_offer lin3e38_up lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e251_loaded lin3e236_deposit lin3e223_place lin3e251_deposit lin3e230_cost lin3e251_offer lin3e246_frozen lin3e230_tight lin3e236_fresh lin3e38_up lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.PEc lin3e238_cross.topSix newLv lin3e9_inv.gz.
Lemma fill_bound ka r h u rs y gf :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 snd (fill3 ka r u rs y)=Some gf ->
 (thirdGap (front3 ka) gf<=Z.of_nat y+32*p4 (front3 ka))%Z.
Proof.
 intros K F Len Al E.
 set (d:=shift3 ka u r) in *. set (st:=freshL rs y) in *.
 pose proof (series_cap ka r h u rs F ltac:(lia)) as C.
 pose proof (proj2 (proj2 (proj1 (front_last ka d st K Al C)))) as A.
 pose proof (proj1 (next_zone ka r h u st K F ltac:(lia)
   ltac:(change (length rs+u<=h);lia) Al I)) as M.
 set (st1:=start3 ka r u rs y) in *.
 pose proof (series_cap ka r h (S u) (rsOf st1) F ltac:(unfold st1;rewrite start3_length;lia)) as T.
 pose proof (proj1 (proj2 (proj1 (front_last ka (shift3 ka (S u) r) st1 K M T)))) as B.
 change (Some (frozen (front3 ka) y (frontLast ka d st)
    (frontLast ka (shift3 ka (S u) r) st1))=Some gf) in E.
 injection E as E. rewrite <- E. exact (frozen_upper3 ka y _ _ K A B).
Qed.
Lemma issued_bound ka r h u rs y a b :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 issued4 ka (shift3 ka (3+u) r) (fill3 ka r u rs y) a b ->
 (Z.of_nat b<=Z.of_nat y+32*p4 (front3 ka))%Z.
Proof.
 intros K F Len Al (g & gf & rho & m & s & inc & S0 & M & _ & E).
 pose proof (fill_bound ka r h u rs y gf K F Len Al (f_equal snd S0)).
 pose proof (proj1 (expense_limit (front4 ka) s (proj1 (regA_PL ka 3 K))
    (proj1 (proj1 M)))) as C.
 unfold upperCost in E. lia.
Qed.
