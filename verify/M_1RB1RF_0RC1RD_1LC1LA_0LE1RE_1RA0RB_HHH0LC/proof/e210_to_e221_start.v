(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e115_to_e362_gate e126_to_e402_gate e196_to_e205_collision e197_to_e213_contact
 e213_to_e220_choice e213_to_e221_partial e36_to_e78_old e74_to_e196_spill e84_to_zq_form e89_to_e701_range.
From L3 Require lin3e221_loop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e210_six.
Import lin3r_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e205_turn lin3e205_pair lin3e36_resK.
Lemma count m : Nat.even m=true -> cntA m true=cntF m.
Proof. intro E. unfold cntA,cntF. rewrite E. reflexivity. Qed.
Lemma small n : Z.of_nat n=1957%Z -> 6<=n.
Proof. lia. Qed.
Lemma sub6 n : 6<=n -> n-4=S (S (n-6)).
Proof. lia. Qed.
Definition left6 L := resN L (List.map (lin3e78_old.chk 5) (seq 7 (cntA 2 true-6))).
Local Opaque cntA lin3e78_old.chk P0K.
Lemma take2 L (f:nat->nat*list ps) n v r :
 lin3w_wipe.CHr (resN L (List.map f (seq 5 (S (S n))))) [2;v] [Tp] r =
 lin3w_wipe.CHr (resN (resN L (List.map f (seq 7 n))) [f 5;f 6]) [2;v] [Tp] r.
Proof. cbn [seq List.map]. destruct (f 5),(f 6). reflexivity. Qed.
Lemma six_input L v r :
 lin3w_wipe.CHr (residual 2 true L) [2;v] [Tp] r =
 input 5 (i0K 5+1) v (left6 L) r.
Proof.
 unfold residual,left6,input. cbv zeta.
 assert (T: 6<=cntA 2 true).
 { destruct cntF_vals as (_ & F & _). rewrite (count 2 eq_refl). exact (small _ F). }
 rewrite (sub6 _ T). change (S 2+2) with 5. change (i0K 5+1) with 5. change (1+4) with 5. exact (take2 L (lin3e78_old.chk 5) (cntA 2 true-6) v r).
Qed.
Lemma enough5 : fitsK 5 3.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
End lin3e210_six.

Module lin3e221_start.
Import List lin3r_rules lin3c3_marker lin3e203_ret lin3e213_pair lin3e210_pair lin3e115_entry lin3e212_place lin3e210_six lin3e203_parent
 lin3e201_apply lin3e218_pair lin3e115_e2 lin3e137_cnt lin3e221_blocks lin3e221_place lin3e221_partial lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition count5 := cntA 2 true.
Lemma enough_pairs : 16<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Theorem normalize_six n nn a v g h r l :
 ready_pair n nn a v g h ->
 let ka:=level n in
 let R:=end_train (countT ka) g (mk6 *> end_train (sizeV (t0 n)) h r) in
 exists c, atNext ka a v l R -[tm]->+ c /\
 pairState ka a 0 (Placed (tailgap ka a v)) l (rearTrains n g h r) c.
Proof.
 intros (F & J & G & B & _) ka R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place ka nn a v K F ltac:(lia) G B) as ((W & _) & P).
 exists (unitA ka a v l R). split;[exact (P _ _)|].
 split;[|exact (conj W eq_refl)].
 pose proof (tok1_ge ka nn K F a ltac:(lia)).
 unfold token_floor,i4K. split;[lia|intros j Y;lia].
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K sizeM lin3e209_supply.tsize lin3e35_kap.PK firstT count5 cntA lin3e78_old.chk.
End lin3e221_start.
