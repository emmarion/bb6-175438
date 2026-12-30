(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d25_to_s5_absorb e272_to_e424_suffix e28_to_e28_merge e40_to_e273_merge e9_to_e16_pi r_to_t_count.
From L3 Require lin3e36_deb lin3e19_cert lin3s7_blk lin3k_phi lin3b1_jump.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e580_sound.
Import lin3e36_deb lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert lin3e272_landing lin3zg_tail lin3e272_gate lin3e28_cert lin3e273_merge.
Local Open Scope Z_scope.
Definition allGate n a j k y :=
 (lin3e273_merge.gate n a j k y || (gateT (carryB BA) n a j k y || gateT (carryB DA) n a j k y))%bool.
(* every window, for every hit value with 15Y < 44*4^n *)
Theorem all_sharp P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (15*Y<44*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros -> L R G E B T W. destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 assert (V:Z.of_N (Z.to_N Y)=psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))
   by (rewrite Z2N.id by exact B; symmetry; exact E).
 assert (U:(15*Z.to_N Y<44*4^N.of_nat (S P))%N).
 { apply N2Z.inj_lt. rewrite !N2Z.inj_mul,Z2N.id by exact B. rewrite N2Z.inj_pow,nat_N_Z. exact T. }
 assert (H:(rho<=LpN (S P)-1)%N) by lia.
 unfold allGate,lin3e273_merge.gate in W. rewrite !orb_true_iff in W. destruct W as [[W|W]|[W|W]].
 - exact (cert_numC_sharp P rho g _ y _ a j k L H G D A V U W).
 - exact (carry_child CA P rho g _ y _ a j k L H G D A V U W).
 - exact (carry_child BA P rho g _ y _ a j k L H G D A V U W).
 - exact (carry_child DA P rho g _ y _ a j k L H G D A V U W).
Qed.
Theorem all_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T. apply (all_sharp P n rho g Y a j k H L R G E B). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n)). lia.
Qed.
End lin3e580_sound.

Module lin3e581_pair.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e272_landing lin3zg_tail.
Local Open Scope N_scope.
(* Adding four produces an ordinary D. Marking it for the child
   retains its Tv and increases its slack. The two digits absorb
   the carry, leaving the quotient by 64 unchanged. *)
Lemma carry_test t n h y :
 (2<=h)%nat -> (y+1) mod 64=residue t -> okW (lowW (y+5) h) ->
 y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 carryB t n h (y+1)=true.
Proof.
 destruct h as [|[|i]]; [lia|lia|]. intros _ R V B.
 set (e:=y+1) in *. replace (y+5) with (e+4) in V,B by (unfold e;lia).
 assert (A:residue t+4<64) by (destruct t;reflexivity).
 pose proof (N.div_mod e 64 ltac:(lia)) as D.
 assert (Q:(e+4)/64=e/64) by (symmetry;apply (N.div_unique _ _ _ (residue t+4));lia).
 assert (L:(e+4) mod 64=residue t+4) by (symmetry;apply (N.mod_unique _ _ (e/64));lia).
 set (u:=lowW (4*(e/64)) i).
 assert (X:lowW (e+4) (S (S i))=u++[dst t;pD]).
 { rewrite read_two,Q,L. destruct t; reflexivity. }
 pose proof (Tv_lowW (e+4) (S (S i))) as T. rewrite X in V,T.
 rewrite (N.mod_small (e+4) (4^N.of_nat (S (S (S i))))) in T by (clear - B;lia).
 assert (W:okW (u++[dst t;pDp])).
 { apply (okW_swap _ _ _ (NF_lowW _ _) V); [destruct t;split;discriminate|destruct t;reflexivity]. }
 unfold carryB. cbv zeta. rewrite (N.mod_small e) by (clear - B;lia). fold u. rewrite R,(okW_okb _ W).
 rewrite !andb_true_iff,N.leb_le. split;[split;destruct t;reflexivity|].
 rewrite Tv_app in T |- *. change (Tv [dst t;pDp]) with (Tv [dst t;pD]).
 cbn [length] in T |- *. clear - T B. lia.
Qed.
End lin3e581_pair.
