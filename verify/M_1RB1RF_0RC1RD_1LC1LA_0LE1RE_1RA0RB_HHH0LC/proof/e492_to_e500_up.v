(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d31_to_e16_pi d40_to_r20_jumpc e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e213_to_e220_choice e222_to_e364_carry
 e229_to_e549_four e232_to_e493_land e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10
 e481_to_e597_fixed e482_to_e492_rem e482_to_e492_test e488_link_to_link e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e492_cycle.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law lin3e92_inv lin3e481_mod lin3e482_bill lin3e222_guard lin3e488_res lin3e37_winc lin3e37_lean
 lin3e492_rem lin3e94_reg lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma balance_cycle M b x y t l p u a d h r :
 3*b=96*(M*h)-45*p-78 ->
 3*p=46*u-16 ->
 15*x=107-1010*u-1021*r+M*a ->
 15*y=107-1010*u-256*(1021*r)+M*d ->
 l=128*(M*h)*t+b-(128*(M*h)+1)*x-4*y ->
 exists z,15*l=1600*u+275+1021*1025*r+M*z.
Proof.
 intros H P X Y L. exists (480*h+1920*h*(t-x)-a-4*d).
 ring_simplify. ring_simplify in L. lia.
Qed.
Definition cycle_res ka i j w :=
 (-adjust w*(1600*p4 ka+275+1021*1025*Yq ka i j)) mod p4 w.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem cycle_digits ka i j g w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (2<=j)%nat -> expOK i j -> Z.of_nat g=cycleGap ka i j ->
 childTest ka (i+6) (S (S j)) g mod p4 w=cycle_res ka i j w.
Proof.
 intros K W J E G.
 assert (E1:expOK (i+2) (S j)) by (unfold expOK in *;lia).
 destruct (rem_digits ka (i+2) (S j) w K W ltac:(lia) E1) as [a A].
 destruct (rem_digits ka (i+4) (S j) w K W ltac:(lia) ltac:(unfold expOK in *;lia)) as [d D].
 replace (i+4)%nat with (i+2+2)%nat in D by lia.
 rewrite (Yq_i2 ka K (i+2)%nat (S j) ltac:(lia) E1) in D.
 rewrite (Yq_next ka K i j J E) in A,D.
 replace (i+2+2)%nat with (i+4)%nat in D by lia.
 assert (P:3*Z.of_nat (PK ka)=46*p4 ka-16).
 { pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)). unfold PK. rewrite p4_eq. lia. }
 destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [h H].
 pose proof (Br_K ka K) as B. rewrite H in B.
 unfold cycle_res.
 assert (L:childTest ka (i+6) (S (S j)) g=
   128*(p4 w*h)*remT ka (i+6) (S (S j))+
    (PEK ka+PE8K ka-OGK ka+KKv ka+UKKv ka+8)-
    (128*(p4 w*h)+1)*remT ka (i+2) (S j)-4*remT ka (i+4) (S j)).
 { unfold childTest. rewrite G. unfold cycleGap. rewrite H. ring. }
 destruct (balance_cycle _ _ _ _ _ _ _ _ _ _ _ _ B P A D L) as [z Z]. exact (residue15 _ _ _ z Z).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e492_cycle.

Module lin3e492_quick.
Import lin3e35_kap lin3e92_inv lin3e482_checkwin lin3e222_guard lin3e481_width lin3e28_cert lin3e488_link lin3e492_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition next_test_at ka i j d :=
 wquick (Z.to_N (92*((p4 ka-1)/3)+24)) (ka+4) (ka+d) 0
   (Z.to_N (cycle_res ka i j (S (ka+d)))).
Theorem next_window ka i j g d :
 6<=ka -> 2*S (ka+d)<=P0K ka -> 2<=j -> expOK i j ->
 Z.of_nat g=cycleGap ka i j ->
 (0<=childTest ka (i+6) (S (S j)) g)%Z ->
 winC (child_size ka) (ka+4) (ka+d) 0
 (Z.to_N (childTest ka (i+6) (S (S j)) g) mod 4^N.of_nat (S (ka+d)))=
 next_test_at ka i j d.
Proof.
 intros K W J E G H.
 pose proof (cycle_digits ka i j g (S (ka+d)) ltac:(lia) W J E G) as T.
 unfold next_test_at. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try lia;apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S (ka+d))). rewrite N2Z.id. reflexivity.
Qed.
Lemma short_tests ka : 6<=ka<38 -> next_test_at ka 12 3 6=true.
Proof.
 intro K. assert (A:forallb (fun k=>next_test_at k 12 3 6) (seq 6 32)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
End lin3e492_quick.

Module lin3e492_prove.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e492_cycle
 lin3e492_quick lin3e492_map lin3e492_test lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma num_residue n :
 cycle_res (n+38) 12 3 (S (n+44))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+44))=1237940039285380274899124224*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+38)=75557863725914323419136*p4 n).
 { rewrite p4plus. change (p4 38) with 75557863725914323419136. ring. }
 assert (A:15*Z.of_N (number n)=1600*p4 (n+38)+275+1021*1025*Yq (n+38) 12 3+p4 (S (n+44))*(-49712395556487168000)).
 { unfold Yq,cqK. change (1021^Z.of_nat (3-2)) with 1021.
   change (p2 (4*Z.of_nat 12-6-8*Z.of_nat (3-2))) with 17179869184.
   change (uK (n+38)) with (4^Z.of_nat (n+38)). rewrite <-p4_eq,E,F. lia. }
 unfold cycle_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem full_test ka : 6<=ka -> next_test_at ka 12 3 6=true.
Proof.
 intro K. destruct (le_dec 38 ka) as [H|H];[|apply short_tests;lia].
 unfold next_test_at. rewrite <-compact_size by exact K.
 set (n:=ka-38). assert (D:ka=n+38) by (unfold n;lia).
 replace (ka+6) with (n+44) by lia. replace (ka+4) with (n+42) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (fits_digits ka K). lia.
 - apply (proj2 (min_width ka (n+42) ltac:(lia))). lia.
Qed.
Lemma width_room ka : 6<=ka -> 2*S (ka+6)<=P0K ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Theorem next_child_window ka g : 6<=ka -> Z.of_nat g=cycleGap ka 12 3 ->
 (0<=childTest ka 18 5 g)%Z ->
 winC (child_size ka) (ka+4) (ka+6) 0
  (Z.to_N (childTest ka 18 5 g) mod 4^N.of_nat (S (ka+6)))=true.
Proof.
 intros K G Y. exact (eq_trans
   (next_window ka 12 3 g 6 K (width_room ka K) ltac:(lia) ltac:(unfold expOK;lia) G Y)
   (full_test ka K)).
Qed.
End lin3e492_prove.

Module lin3e492_up.
Import lin3r_rules lin3b1_jump lin3e213_contact lin3e35_kap lin3e213_pair lin3e37_lean lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice
 lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e222_guard lin3e222_child lin3e222_values lin3e492_prove
 lin3e492_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem build_wide ka i j w rho m d :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> let Y:=childTest ka i j w in
 0<=Y -> 2*Y<=m5K ka ->
 winC (2*S (PK ka)+2) (ka+4) (ka+d) 0
     (Z.to_N Y mod 4^N.of_nat (S (ka+d)))=true ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H y A B V P. unfold y in *. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ (ka+4) (ka+d) 0 (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. clear;lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - exact A.
 - rewrite Y. exact B.
 - rewrite Y. exact V.
Qed.
Theorem cycle_ascent ka w rho m g l Xs r :
 (6<=ka)%nat -> (4100<=w)%nat -> paidM ka 18 5 rho m ->
 Z.of_nat w=cycleGap ka 12 3 -> ccUK ka<=Z.of_nat g ->
 0<signedM ka 18 5 w /\
 exists s n, childNumbers ka 18 5 w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka 12 3 w K ltac:(clear;lia) ltac:(unfold expOK;(clear;lia)) ltac:(clear - K;lia) A) as [L U].
 destruct (build_wide ka 18 5 w rho m 6 H W M L U (next_child_window ka w K A L))
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka 18 5 w) in L;(clear - L;lia)|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
End lin3e492_up.

Module lin3e497_range.
Import lin3e492_quick.
Local Open Scope nat_scope.
Lemma early_window ka : 6<=ka<56 -> next_test_at ka 20 5 9=true.
Proof.
 intro K.
 assert (V:forallb (fun k=>next_test_at k 20 5 9) (seq 6 50)=true) by ((lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end)).
 rewrite forallb_forall in V. apply V. apply in_seq. lia.
Qed.
End lin3e497_range.

Module lin3e497_prove.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e492_cycle
 lin3e492_quick lin3e497_range lin3e497_map lin3e497_test lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma num_residue n :
 cycle_res (n+56) 20 5 (S (n+65))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+65))=5444517870735015415413993718908291383296*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+56)=5192296858534827628530496329220096*p4 n).
 { rewrite p4plus. change (p4 56) with 5192296858534827628530496329220096. ring. }
 assert (A:15*Z.of_N (number n)=1600*p4 (n+56)+275+1021*1025*Yq (n+56) 20 5+p4 (S (n+65))*(-53065973080371240854618112000)).
 { unfold Yq,cqK. change (1021^Z.of_nat (5-2)) with 1064332261.
   change (p2 (4*Z.of_nat 20-6-8*Z.of_nat (5-2))) with 1125899906842624.
   change (uK (n+56)) with (4^Z.of_nat (n+56)). rewrite <-p4_eq,E,F. lia. }
 unfold cycle_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem full_test ka : 6<=ka -> next_test_at ka 20 5 9=true.
Proof.
 intro K. destruct (le_dec 56 ka) as [H|H];[|apply early_window;lia].
 unfold next_test_at. rewrite <-compact_size by exact K.
 set (n:=ka-56). assert (D:ka=n+56) by (unfold n;lia).
 replace (ka+9) with (n+65) by lia. replace (ka+4) with (n+60) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
 - apply (proj2 (min_width ka (n+60) ltac:(lia))). lia.
Qed.
Lemma width_room ka : 6<=ka -> 2*S (ka+9)<=P0K ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Theorem next_child_window ka g : 6<=ka -> Z.of_nat g=cycleGap ka 20 5 ->
 (0<=childTest ka 26 7 g)%Z ->
 winC (child_size ka) (ka+4) (ka+9) 0
  (Z.to_N (childTest ka 26 7 g) mod 4^N.of_nat (S (ka+9)))=true.
Proof.
 intros K G Y. exact (eq_trans
   (next_window ka 20 5 g 9 K (width_room ka K) ltac:(lia) ltac:(unfold expOK;lia) G Y)
   (full_test ka K)).
Qed.
End lin3e497_prove.

Module lin3e497_up.
Import lin3r_rules lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e222_values
 lin3e492_band lin3e492_up lin3e497_prove.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem second_ascent ka w rho m g l Xs r :
 (6<=ka)%nat -> (4100<=w)%nat -> paidM ka 26 7 rho m ->
 Z.of_nat w=cycleGap ka 20 5 -> ccUK ka<=Z.of_nat g ->
 0<signedM ka 26 7 w /\
 exists s n, childNumbers ka 26 7 w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G. assert (H:(3<=ka)%nat) by (clear - K;lia).
 destruct (cycle_bounds ka 20 5 w K ltac:(clear;lia) ltac:(unfold expOK;(clear;lia)) ltac:(clear - K;lia) A) as [L U].
 destruct (build_wide ka 26 7 w rho m 9 H W M L U (next_child_window ka w K A L))
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka 26 7 w) in L;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
End lin3e497_up.

Module lin3e500_up.
Import lin3r_rules lin3e35_kap lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child
 lin3e222_values lin3e492_band lin3e492_up lin3e492_quick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem tested_ascent ka i j d w rho m g l Xs r :
 (6<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 (2*S (ka+d)<=P0K ka)%nat -> next_test_at ka i j d=true ->
 (4100<=w)%nat -> paidM ka (i+6) (S (S j)) rho m ->
 Z.of_nat w=cycleGap ka i j -> ccUK ka<=Z.of_nat g ->
 0<signedM ka (i+6) (S (S j)) w /\
 exists s n, childNumbers ka (i+6) (S (S j)) w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K J E I R T W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka i j w K J E I A) as [L U].
 rewrite <-(next_window ka i j w d K R J E A L) in T.
 destruct (build_wide ka (i+6) (S (S j)) w rho m d H W M L U T)
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka (i+6) (S (S j)) w) in L;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
End lin3e500_up.
