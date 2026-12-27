(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e12_to_e17_bval e17_to_f74_low
 e224_to_e483_uniform e229_to_e233_mark e22_to_e122_dig e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e292_to_e348_band e292_to_e624_price e30_to_e40_chk e82_to_e456_cap e84_to_zq_form e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_account.
Import lin3e16_turn lin3e136_gap lin3e213_train lin3e233_word lin3e233_middle lin3e38_lvk lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e82_word
 lin3e17_any lin3e15_psi lin3e107_cfold lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e190_merge lin3e194_cut lin3e232_odd lin3e196_contact lin3e122_dig
 lin3e65_child lin3e191_boundary lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma no_truncation q s G m :
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 let j:=stopAt F U in let h:=remGap F U in
 (s<=2*LpN q)%N ->
 cellsFN F j+h<=mass F s (N.to_nat m) (N.to_nat G).
Proof.
 intros F U j h T.
 assert (K:famOK F) by (right;reflexivity).
 assert (B:(s<=maxSN F)%N) by exact T.
 assert (A:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (proj1 (exact_stop F U K
    (Z.le_trans _ _ _ A (increasing F s _ K (N.le_refl _) B)))) as C.
 change (cutoff F j h U) in C.
 pose proof (cutoff_le _ _ _ _ _ K C A) as D.
 pose proof (proj1 (proj2 C)) as E.
 unfold U,offset,psi in E. unfold mass. lia.
Qed.
End lin3e292_account.

Module lin3e292_price.
Import lin3e20_zone lin3e213_train lin3e216_room lin3e233_middle lin3e292_room lin3e38_lvk lin3e292_end lin3e292_choose lin3t_round lin3b1_jump
 lin3r13_psi lin3e190_merge lin3e292_return lin3e237_value lin3e276_enter lin3e257_div lin3e16_turn lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma back_large o q p I B :
 separation q p -> lin3e233_middle.middle q I ->
 p4 (p+q)+2<=backValue o q p I B.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (K & G & _).
 pose proof (proj2 (train_lower _ _ _ K G)) as T.
 set (z:=heightAt o q p). fold (heightAt o q p) in T. fold z in T.
 assert (J:(20<=z)%nat) by (destruct A;unfold z,heightAt,widthAt;destruct o;lia).
 pose proof (p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (p+q) z ltac:(unfold z,heightAt,widthAt;destruct o;lia)).
 unfold backValue,score,sizeAt. fold z.
 pose proof (four_pos (S (extent o z))).
 unfold exitValue,extent,waitDb in *. destruct o; cbv iota;lia.
Qed.
Definition reading P x g G :=
 price3 P x g / 15 - Z.of_N G - p4 (S (S (Pnx P))) + 4*Z.of_nat (S (Pnx P))+9.
Definition weight P x g G :=
 Z.to_nat (token P x g-5-price3 P x g/15+Z.of_N G).
Definition returned P x g G p :=
 let I:=reading P x g G in backValue (parity I) (S (Pnx P)) p I (weight P x g G).
Local Opaque p4 price3 token.
Lemma read_child P x g G s m :
 let q:=S (Pnx P) in
 measured_child P x g s m ->
 reading P x g G=atOdd q s G /\
 weight P x g G=mass (FO q t1) s (N.to_nat m) (N.to_nat G).
Proof.
 intros q (_ & E & J). fold q in E.
 assert (D:price3 P x g/15=psi (FO q tE) s) by lia.
 unfold reading,weight,atOdd. fold q. rewrite D. split;[reflexivity|].
 pose proof (psi_t1 q s) as T. unfold psi in T. unfold psi,mass. lia.
Qed.
End lin3e292_price.

Module lin3e292_send.
Import lin3e233_middle lin3e246_phase lin3e292_room lin3e292_choose lin3m2_ahalf lin3r_rules lin3t_round lin3b1_jump lin3e190_merge lin3e194_cut
 lin3e292_return lin3e292_account lin3e276_enter lin3e292_price lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition choice P x g G := parity (reading P x g G).
Definition savedSize P x g G p := sizeAt (choice P x g G) (S (Pnx P)) p.
Definition amount P x g G p := Z.to_N (returned P x g G p).
Local Opaque p4 Pnx backValue lin3e237_value.price3 lin3e257_div.token.
Theorem send_direct P x g G s m p l c :
 let q:=S (Pnx P) in let a:=amount P x g G p in
 separation q p -> measured_child P x g s m ->
 stoppedOdd q (WOv (S (S p)) *> 0inf) c l s m G ->
 (2<=a)%N /\ (p4 (p+q)<=Z.of_N (a-2))%Z /\
 c -[tm]->+ backState (choice P x g G) (savedSize P x g G p) l (N.to_nat a).
Proof.
 intros q a A M (Hit & Band & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (lin3e351_odd.odd_exact q j h s G ltac:(destruct A;lia) Hit Band) as (W & R & E & D).
 rewrite D. set (I0:=atOdd q s G) in *.
 destruct (direct_return q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (t & T & V & Run).
 rewrite Nat2N.id in V,Run. fold F in E. rewrite E in V.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in V by lia.
 destruct (read_child P x g G s m M) as (L & J). fold q I0 F B in L,J.
 assert (Y:Z.of_nat t=returned P x g G p) by (unfold returned;rewrite L,J;exact V).
 assert (Z0:a=N.of_nat t) by (unfold a,amount;rewrite <-Y;lia).
 rewrite Z0, Nat2N.id. split;[lia|]. split.
 - pose proof (back_large (parity I0) _ _ _ B A Band). lia.
 - unfold savedSize,choice. rewrite L. exact Run.
Qed.
End lin3e292_send.
