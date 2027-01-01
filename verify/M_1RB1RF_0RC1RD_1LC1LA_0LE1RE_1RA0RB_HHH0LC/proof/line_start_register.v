(* The register that starts the descent of a line wakes the word in front of it and dies in the gap. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require frozen_contact_table frozen_open line_descent machine_rules margin_small pair_first reading_table register_end register_jump
 register_residue register_round register_state size_level suffix_cross train_left train_step.
From L3 Require Import level_wake margin_law merge_token row_visit size_regular.
Import ListNotations.
Import train_left frozen_contact_table reading_table machine_rules register_round register_jump size_level pair_first level_wake frozen_open
 line_descent register_state merge_token train_step suffix_cross margin_law register_residue.
Local Open Scope nat_scope.
Local Opaque Lp.
(* The register that starts here is in the middle of its range, wakes the word of the dead register in front of it and dies in the gap. *)
Lemma irregular_run n gd g X s B l r c :
 let p:=P0K (S (S n)+2) in let q:=sizeV (t0 n) in
 last_gap n gd -> (1<=X)%Z -> margin 5 X K1 1 (2*p+1) 0 s -> lower s -> (Z.of_nat B<=16*p4 p)%Z -> line_descent.ample q g ->
 holding s B l ([S0]^^gd *> at_B n g r) c ->
 exists h y, (Z.of_nat g-24*p4 q<=Z.of_nat h<=Z.of_nat g)%Z /\
 (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 c -[tm]->* row_visit.ready l ([S0]^^(y-2) *> train Wide q h r).
Proof.
 intros p q (D4 & Dg) X1 M L Bs F Hold. set (t:=t0 n) in *. destruct (sizes n) as (H & Q & _). fold p t in Q. fold t in H. replace (2*p+1) with (4*t+7) in M by (clear - Q;lia).
 destruct (facts n) as (X0 & _). set (x:=level_wake.base n) in *.
 assert (Px:p4 t=x) by exact (register_size.p4_eq t). set (f:=frozen_open.front t). set (T:=(x*x)%Z) in *.
 assert (Pf:p4 f=(16384*(T*x))%Z) by (unfold f,frozen_open.front;replace (3*t+7) with (7+(t+(t+t))) by lia;rewrite !p4plus,Px;change (p4 7) with 16384%Z;unfold T;ring).
 assert (Pq:p4 (4*t+7)=(16384*(T*T))%Z) by (replace (4*t+7) with (7+((t+t)+(t+t))) by lia;rewrite !p4plus,Px;change (p4 7) with 16384%Z;unfold T;ring).
 assert (TT:(1000000*(T*x)<=T*T)%Z).
 { replace (1000000*(T*x))%Z with (T*(1000000*x))%Z by ring. apply Z.mul_le_mono_nonneg_l;[unfold T;clear - X0;nia|]. unfold T. apply Z.mul_le_mono_nonneg_r;lia. }
 pose proof (four_pos f) as F0. rewrite <-Z.mul_assoc in Dg.
 destruct s as [[[j Hd] w] V]. pose proof M as ((-> & Len & -> & Res) & _). destruct Hd as [|? [|]];try discriminate Len.
 destruct (take_blanks X (p4 f) K1 _ (4*t+7) V 1 0 gd B l _ c X1 M ltac:(clear - Pq TT Dg;lia)
  ltac:(change (margin_rate.keep K1 (p4 f)) with (32*p4 f)%Z;clear - Pf Pq TT F0;lia) Hold) as (Hold' & Mgn).
 replace (bres (V-Z.of_nat gd)) with 2 in Mgn by (clear - Res D4;unfold bokP,bres in *;lia).
 assert (Lin:(400*Z.of_nat (3*t+4)<=p4 (f-2))%Z).
 { pose proof (row_constants.p4_lin (3*t+4) ltac:(lia)) as E. replace (f-2) with (S (3*t+4)) by (unfold f,frozen_open.front;lia). rewrite fourS. lia. }
 destruct (cross_frozen 8 f FromEven K1 (f-1) 1 (4*t+7) 2 _ KV 1 q (rN (N.of_nat (visit_leave.paid4 f))) ltac:(discriminate) ltac:(unfold f,frozen_open.front;clear - H;lia)
  ltac:(clear;intros d [(_ & ->)|[(C & _)|(C & _)]];[right;reflexivity|discriminate C|discriminate C]) Mgn
  ltac:(unfold sizeOf,q,sizeV,f,frozen_open.front;clear;cbn;do 3 f_equal;lia)) as (a & len & st & Step & Good & Low & La & Cost).
 pose proof (compare_p4 (f-1) f ltac:(clear;lia)) as Fp.
 pose proof (compare_p4 (3+f) q ltac:(unfold f,frozen_open.front,q,sizeV;clear;lia)) as Up. rewrite p4plus in Up. change (p4 3) with 64%Z in Up. unfold line_descent.ample in F.
 assert (E:at_B n g r=register_end.leftBy K1 0 (f-1) ([S0]^^a *> [S0]^^(g-a) *> r)).
 { rewrite <-zeros_add. replace (a+(g-a)) with g by (clear - F La Cost Up Fp F0;lia). unfold at_B. replace (frozen_open.front (t0 n)) with (S (f-1)) by (unfold f,frozen_open.front;clear;lia). reflexivity. }
 rewrite E in Hold'.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(g-a) *> r) _ Step Hold') as (d & Run & Next).
 destruct (register_dies 8 (p4 f) KV q _ st _ l (g-a) r d ltac:(discriminate) ltac:(rewrite Pf;clear - Pf F0;lia) Good (Low L) ltac:(clear - F La Cost Up Fp F0;lia) Next) as (y & h & (Y & G2) & _ & Die).
 exists h,y. split;[clear - G2 La Cost Up Fp F0 F;lia|]. split;[|exact (evstep_trans _ _ _ _ Run Die)]. split;[exact (proj1 Y)|].
 pose proof (compare_p4 (S p) f ltac:(unfold wide,f,frozen_open.front in *;lia)) as Pp.
 pose proof (margin_small.BQ_lin q) as Bz. rewrite !fourS in *. clear - Y Bs Pp Up F0 Cost Fp Pf Bz Dg. lia.
Qed.
