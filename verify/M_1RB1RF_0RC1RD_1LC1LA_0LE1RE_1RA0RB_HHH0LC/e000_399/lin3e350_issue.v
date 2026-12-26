From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e216_room lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e214_end lin3e245_fire lin3e251_loaded lin3e236_deposit lin3e223_place lin3e213_train lin3e251_deposit lin3e251_offer lin3e236_fresh lin3e348_mod lin3e288_reserve lin3e252_value lin3e257_div lin3e39_inst lin3e350_fill lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cost_multiple ka x g rho m s inc :
 (3<=ka)%nat -> measured4 ka x g rho m s inc -> upperCost (front4 ka) s mod 4=0.
Proof.
 intros K M.
 pose proof (proj2 (measured_data4 _ _ _ _ _ _ _ M)) as E.
 change (15*Z.of_N (bOf (S (front4 ka)) s)=bill (front3 ka) x g) in E.
 pose proof (bill_four (front3 ka) x g (regA_PL ka 2 K)).
 assert (X:Z.of_nat (front4 ka) mod 4=0).
 { change (Z.of_nat (PL ka 3) mod 4=0). destruct (PL_mod4 ka 2). lia. }
 unfold upperCost. lia.
Qed.
Lemma fresh_rich P y e :
 (P+P+7<=e)%nat -> p4 e<=Z.of_nat y -> rich P (N.of_nat (y-2)).
Proof.
 intros D B. pose proof (compare_p4 _ _ D). rewrite !p4plus in H.
 change (p4 7) with 16384 in H. pose proof (four_pos P). unfold rich. nia.
Qed.
Local Open Scope nat_scope.
Theorem issued_mod ka r h u rs y a b e :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 front3 ka+front3 ka+7<=e -> (p4 e<=Z.of_nat y)%Z ->
 issued4 ka (shift3 ka (3+u) r) (fill3 ka r u rs y) a b ->
 (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z.
Proof.
 intros K F Len Al D Y (g & gf & rho & m & s & inc & St & M & _ & E).
 pose proof (cost_multiple _ _ _ _ _ _ _ K M) as C.
 pose proof (fill_mod ka r h u rs y gf K F Len Al (fresh_rich _ _ _ D Y) (f_equal snd St)).
 lia.
Qed.
