From L3 Require lin3e230_cost lin3e230_tight lin3e236_deposit lin3e236_fresh lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e251_loaded lin3e288_reserve lin3e348_residue lin3e38_lvl lin3e38_up lin3e39_inst lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e251_loaded lin3e236_deposit lin3e230_cost lin3e230_tight lin3e236_fresh lin3e38_up lin3e348_residue lin3e288_reserve lin3e39_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.PEc lin3e238_cross.topSix newLv lin3e9_inv.gz.
Lemma fill_mod ka r h u rs y gf :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 rich (front3 ka) (N.of_nat (y-2)) ->
 snd (fill3 ka r u rs y)=Some gf ->
 (thirdGap (front3 ka) gf mod 4=Z.of_nat (y-2) mod 4)%Z.
Proof.
 intros K F Len Al Rich E.
 set (d:=shift3 ka u r) in *. set (st:=freshL rs y) in *.
 pose proof (series_cap ka r h u rs F ltac:(lia)) as C.
 pose proof (proj1 (proj2 (proj1 (front_last ka d st K Al C)))) as A.
 pose proof (proj1 (next_zone ka r h u st K F ltac:(lia)
   ltac:(change (length rs+u<=h);lia) Al I)) as M.
 set (st1:=start3 ka r u rs y) in *.
 pose proof (series_cap ka r h (S u) (rsOf st1) F ltac:(unfold st1;rewrite start3_length;lia)) as T.
 pose proof (proj1 (proj2 (proj1 (front_last ka (shift3 ka (S u) r) st1 K M T)))) as B.
 change (Some (frozen (front3 ka) y (frontLast ka d st)
    (frontLast ka (shift3 ka (S u) r) st1))=Some gf) in E.
 injection E as E. rewrite <- E. pose proof (proj2 (proj2 (proj1 (front_last ka (shift3 ka (S u) r) st1 K M T)))) as U.
 assert (N:(Z.of_nat (front3 ka) mod 4=0)%Z).
 { change (Z.of_nat (PL ka 2) mod 4=0)%Z. destruct (PL_mod4 ka 1). lia. }
 rewrite <- (nat_N_Z (y-2)).
 exact (save_mod (front3 ka) (N.of_nat (y-2)) _ _ (regA_PL ka 2 K) N Rich A B U).
Qed.
