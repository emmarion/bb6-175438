From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e30_carry lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e38_lvl lin3e38_up lin3e251_deposit lin3e39_inst lin3e40_w4 lin3e254_affine lin3e253_space lin3e253_merge lin3e253_offer lin3e254_series lin3e38_inv lin3e40_chk lin3e254_cap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma open_zone4 ka d st X :
 hasSpace st -> capS (lamT 2) ((kapT ka 2)) (M4K ka) d (rsOf st) ->
 upP (front4 ka) (lamT 2) ((kapT ka 2)) (M4K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,advance4 ka d st,[]).
Proof.
 intros H C. assert (E:capSb (lamT 2) ((kapT ka 2)) (M4K ka) d (rsOf st)=true)
   by (apply Z.leb_le;exact C).
 destruct st as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb (lamT 2) ((kapT ka 2)) (M4K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Theorem next_zone4 ka r h n st :
 let d:=shift4 ka n r in let st':=advance4 ka d st in
 (3<=ka)%nat -> series4 ka r h -> (S n<=h)%nat -> (length (rsOf st)+n<=h)%nat ->
 aligned4 ka d st -> hasSpace st ->
 aligned4 ka (shift4 ka (S n) r) st' /\
 acts4 ka d st st'.
Proof.
 intros d st' K F J L A H.
 pose proof (lvg4_K ka K) as V. change (PL ka 3) with (front4 ka) in V.
 pose proof (series_cap4 ka r h n (rsOf st) F L) as C.
 assert (U:forall X:N,
   AscV (front4 ka) (Z.of_N X) d (zone4 ka st) X (zone4 ka st') /\
   pre4 ka st' /\ match rsOf st' with []=>True | x::_=>x=d end).
 { intro X. exact (upPG_ok _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      V ltac:(intros;discriminate) _ _ _ _ _ _ _
      (open_zone4 ka d st X H C) A). }
 destruct (U 0%N) as (_ & B & M).
 split;[exact (align4 ka d st' (F _ J) B M)|intro X;exact (proj1 (U X))].
Qed.
