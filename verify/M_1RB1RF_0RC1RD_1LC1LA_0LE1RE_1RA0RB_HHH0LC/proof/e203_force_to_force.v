(* 1 former file, as a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e107_to_e472_return e134_to_i06_rear e210_to_e690_price e242_to_f44_endv e478_to_e478_gen e112_to_e216_room e121_to_e202_path e136_to_e608_balance
 e137_to_e293_walk e201_to_e203_parent e37_to_e127_toti e126_to_e402_gate d18_to_d26_hand r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e203_force.
Import lin3d25_train lin3e131_frzt1 lin3e126_read lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e35_kap lin3e197_dash lin3e200_size lin3e201_law
 lin3e201_apply lin3e202_path lin3e203_parent lin3e216_room lin3e93_sweep lin3e213_contact lin3e366_drop lin3h80_wake lin3h80_last lin3e714_read
 lin3e105_skel lin3e714_reserve.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 Lp.
(* The register that starts here is in the middle of its range, wakes the word of the dead register in front of it and dies in the gap. *)
Lemma irregular_run n gd g X s B l r c :
 let p:=P0K (S (S n)+2) in let q:=sizeV (t0 n) in
 last_gap n gd -> (1<=X)%Z -> margin 5 X K1 1 (2*p+1) 0 s -> lower s -> (Z.of_nat B<=16*p4 p)%Z -> lin3e218_space.ample q g ->
 holding s B l ([S0]^^gd *> at_B n g r) c ->
 exists h y, (Z.of_nat g-24*p4 q<=Z.of_nat h<=Z.of_nat g)%Z /\
 (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 c -[tm]->* lin3t_round.CHr l [2;y] [Tp] (openTrain Wide (q-1) h r).
Proof.
 intros p q (D4 & Dg) X1 M L Bs F Hold. set (t:=t0 n) in *. destruct (sizes n) as (H & Q & _). fold p t in Q. fold t in H. change (2*p+1) with (wide p) in M. rewrite Q in M.
 destruct (facts n) as (X0 & _). set (x:=lin3e200_size.base n) in *.
 assert (Px:p4 t=x) by exact (lin3e93_sweep.p4_eq t). set (f:=front t). set (T:=(x*x)%Z) in *.
 assert (Pf:p4 f=(16384*(T*x))%Z) by (unfold f,front;replace (3*t+7) with (7+(t+(t+t))) by lia;rewrite !p4plus,Px;change (p4 7) with 16384%Z;unfold T;ring).
 assert (Pq:p4 (4*t+7)=(16384*(T*T))%Z) by (replace (4*t+7) with (7+((t+t)+(t+t))) by lia;rewrite !p4plus,Px;change (p4 7) with 16384%Z;unfold T;ring).
 assert (TT:(1000000*(T*x)<=T*T)%Z).
 { replace (1000000*(T*x))%Z with (T*(1000000*x))%Z by ring. apply Z.mul_le_mono_nonneg_l;[unfold T;clear - X0;nia|]. unfold T. apply Z.mul_le_mono_nonneg_r;lia. }
 pose proof (four_pos f) as F0. rewrite <-Z.mul_assoc in Dg.
 destruct s as [[[j Hd] w] V]. pose proof M as ((-> & Len & -> & Res) & _). destruct Hd as [|? [|]];try discriminate Len.
 destruct (take_blanks X (p4 f) K1 _ (4*t+7) V 1 0 gd B l _ c X1 ltac:(discriminate) M ltac:(clear - Pq TT Dg;lia)
  ltac:(change (lin3xs6_rel.keep K1 (p4 f)) with (32*p4 f)%Z;clear - Pf Pq TT F0;lia) Hold) as (Hold' & Mgn).
 replace (bres (V-Z.of_nat gd)) with 2 in Mgn by (clear - Res D4;unfold bokP,bres in *;lia).
 assert (Lin:(400*Z.of_nat (3*t+4)<=p4 (f-2))%Z).
 { pose proof (lin3e38_lvk.p4_lin (3*t+4) ltac:(lia)) as E. rewrite <-lin3e93_sweep.p4_eq in E. replace (f-2) with (S (3*t+4)) by (unfold f,front;lia). rewrite fourS. lia. }
 destruct (cross_frozen 8 f FromEven K1 (f-1) 1 (4*t+7) 2 _ KV 1 (3+(S (4*t+7)+(S (f-1)-1))) _ ltac:(discriminate) ltac:(unfold f,front;clear - H;lia) ltac:(rewrite lin3e123_tg.BQ_lin;replace (f-1) with (S (f-2)) by (unfold f,front;clear;lia);rewrite fourS;clear - Lin H;unfold f,front in *;lia) (le_n 1)
  ltac:(clear;intros d [(_ & ->)|[(C & _)|(C & _)]];[right;reflexivity|discriminate C|discriminate C]) Mgn eq_refl) as (a & len & st & Step & Good & Low & La & Cost).
 pose proof (compare_p4 (f-1) f ltac:(clear;lia)) as Fp. replace (3+(S (4*t+7)+(S (f-1)-1))) with q in Good by (unfold q,sizeV,f,front;clear;lia).
 pose proof (compare_p4 (3+f) q ltac:(unfold f,front,q,sizeV;clear;lia)) as Up. rewrite p4plus in Up. change (p4 3) with 64%Z in Up. unfold lin3e218_space.ample in F.
 assert (E:at_B n g r=lin3e136_frz.leftBy K1 0 (f-1) ([S0]^^a *> [S0]^^(g-a) *> r)).
 { rewrite <-zeros_add. replace (a+(g-a)) with g by (clear - F La Cost Up Fp F0;lia). unfold at_B. replace (front (t0 n)) with (S (f-1)) by (unfold f,front;clear;lia). reflexivity. }
 rewrite E in Hold'.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(g-a) *> r) _ Step Hold') as (d & Run & Next).
 destruct (register_dies 8 (p4 f) KV q _ st _ l (g-a) r d ltac:(discriminate) ltac:(rewrite Pf;clear - Pf F0;lia) Good (Low L) ltac:(clear - F La Cost Up Fp F0;lia) Next) as (y & h & (Y & G2) & _ & Die).
 exists h,y. split;[clear - G2 La Cost Up Fp F0 F;lia|]. split;[|exact (evstep_trans _ _ _ _ Run Die)]. split;[exact (proj1 Y)|].
 pose proof (compare_p4 (S p) f ltac:(unfold wide,f,front in *;lia)) as Pp.
 pose proof (lin3e123_tg.BQ_lin q) as Bz. rewrite !fourS in *. clear - Y Bs Pp Up F0 Cost Fp Pf Bz Dg. lia.
Qed.
End lin3e203_force.
