From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e218_pair lin3e221_partial lin3e190_merge lin3e213_train lin3e218_limit lin3e218_zero lin3e218_return lin3e215_cut lin3r20_round lin3e355_mass lin3e221_loop lin3e219_path.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma two_trains p q z V B g :
 let m:=count0 z V (massO p B g+trainMass q) in (0<m)%nat ->
 Z.of_nat m mod 4=(Z.of_nat B+Z.of_nat g) mod 4.
Proof.
 intros m M. pose proof (mass_formula p). pose proof (mass_formula q).
 assert (A:lin3e190_merge.bias nil (width0 z) tE= -4*Z.of_nat (width0 z)-8).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold m,count0,massO,lin3e218_limit.credit in M |- *. lia.
Qed.
Lemma count_four n nn a v g h :
 ready_pair n nn a v g h ->
 Z.of_nat (returnCount n a v g) mod 4=
 (Z.of_nat v+Z.of_nat g+correction (level n) a+1) mod 4.
Proof.
 intro H.
 destruct (pair_return n nn a v 0inf g h 0inf H) as (rho & k & S0 & (_ & P) & _).
 unfold outputB in P. rewrite (mass_exact _ _ _ _ _ S0) in P.
 pose proof (start_total (S (S n)+2) a v rho k ltac:(unfold level;lia) S0) as B.
 unfold returnCount. cbv zeta.
 rewrite two_trains by (pose proof (depth_formula n);lia).
 unfold PK in B. unfold level. clear - B. lia.
Qed.
