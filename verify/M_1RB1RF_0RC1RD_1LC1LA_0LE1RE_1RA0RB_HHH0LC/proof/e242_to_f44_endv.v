(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room e126_to_e402_gate e131_to_f79_base e133_to_e240_wake
 e136_to_e608_balance e17_to_e54_endl e210_to_e690_price e22_to_e57_ev e311_to_e525_entry e37_to_e127_toti e50_to_e87_run e52_to_e52_e2
 e53_to_e231_rear e59_to_f07_parent e84_to_e734_frozen e93_to_e191_boundary r_to_t_count c1_to_s8_bor e478_to_e478_gen e134_to_i06_rear
 e107_to_e472_return e111_conv_to_int c3_to_d16_seeds.
From L3 Require lin3b1_jump lin3e131_tgw lin3e476_step lin3e82_word lin3e93_sweep lin3k_phi lin3r_rules lin3e105_skel lin3e131_frzt1 lin3c1_entry
 lin3e107_cons lin3r_round.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e626_kind.
(* A contact leaves the word of a register that had no head digit as KE. The rows
   above ask only for an interval that contains its width. *)
Import lin3e526_join lin3r_rules lin3b2_rle lin3e25_body lin3e59_chain lin3e53_q3 lin3e136_frz.
Definition suffixAt k p r := leftBy k (exitHead 0 k) p r.
Definition suffix s p := suffixAt s p 0inf.
Lemma suffix_blank s p a : suffixAt s p ([S0]^^a *> 0inf)=suffix s p.
Proof. unfold suffix. rewrite zeros_inf. reflexivity. Qed.
Definition tailAt (Tail:nat->Prop) R := exists s p,suffix s p=den R 0inf /\ Tail p.
Lemma store_suffix (Tail:nat->Prop) s p : Tail p -> exists R,suffix s p=den R 0inf /\ tailAt Tail R.
Proof.
 intro H. assert (E:Fin (suffix s p)).
 { assert (F:Fin 0inf) by (exists (@nil run);reflexivity). destruct s;[exact (Fin_fzB _ _ F)|exact (Fin_train _ _ _ _ F)|exact (Fin_fzV _)]. }
 destruct E as (R & E). exists R. exact (conj E (ex_intro _ s (ex_intro _ p (conj E H)))).
Qed.
(* The register crosses the far side, pays v and leaves a suffix. *)
Definition leaves (Tail Band:nat->Prop) l src :=
 exists s p v dst,Tail p /\ Band v /\ src -[tm]->+ dst /\ exitForm l v (suffix s p) dst.
(* Every far side does the same. Let s be its size and that of the register
   together. The suffix has size s, s+1 or s+2, and the price is about 4^s. *)
Definition about s v := (lin3e93_sweep.p4 s<=Z.of_nat (v+2)<=2048*lin3e93_sweep.p4 s+2)%Z.
Definition crosses s := leaves (fun p=>s<=p<=s+2) (about s).
End lin3e626_kind.

Module lin3h80_wake.
(* A register crosses the word that an earlier one left, or the far train. Every contact is a row of the table lin3e131_frzt1,
   every train is unit_train and every end is read_to, so one margin holds from the first contact to the last register. *)
Import lin3t_round lin3e51_blife lin3b1_jump lin3k_phi lin3r_round lin3e107_cfold lin3e126_read lin3f79_train lin3f79_base lin3e131_tgw
 lin3e131_frzt1 lin3e123_tg lin3e105_skel lin3e714_reserve lin3e714_step lin3e714_train lin3e734_hold lin3e247_paid lin3e626_kind lin3e136_frz
 lin3e93_sweep lin3e17_val lin3d28_dd lin3e51_wake lin3d25_train lin3e111_marg lin3e213_train lin3e136_gap lin3e714_read lin3e111_int.
(* Every contact wakes the word of every kind. The contact, the train and the end are one step; a counts the blanks used behind the word. *)
Theorem word_wakes j t p b s x d y g : let u:=train_size t (S p) in 9<=p -> prepared t b (6*Lp u) s x -> Train x (dtsN u) d -> Read d (endBy j) (N.of_nat g) y ->
 exists a len,lin3f79_base.StepOKL s (fun r=>leftBy j 0 p ([S0]^^a *> r)) len y /\ a<=len<=17*Lp (S p)+9*S p+80+g.
Proof.
 intros u P Pre Tr En. destruct (left_word j p) as (Y & U & E & O). set (v:=isV j) in *. set (T:=kT j) in *.
 assert (Lu:p<=u<=S p /\ Lp p<=Lp u<=Lp (S p)) by (unfold u;destruct t;cbn [train_size Lp];replace (S p-1) with p by lia;lia).
 pose proof (lin3d18_late.Lp_ge p) as L0. assert (L1:Lp (S p)=4*Lp p+1) by reflexivity.
 assert (C:rl (Tp::T1::Y)+tlen U<=9*S p+14).
 { pose proof (ladder_cells v T (S p) (2*Lp (S p)-1) ltac:(lia)) as C. pose proof (clO_le (S p) (2*Lp (S p)-1)).
   unfold cellsF in C. change (ladder v T (S p)) with (carrier j (S p)) in C. rewrite E in C. cbn [fst snd] in C.
   assert (tlen T<=1) by (unfold T;destruct j;cbn;lia). destruct v;lia. }
 set (c:=rl (Tp::T1::Y)+tlen U) in *. set (m:=8*Lp u+4*S p+3+closing v T).
 assert (Cl:5<=closing v T<=10) by (unfold closing,v,T;destruct j;cbn;lia).
 replace (endBy j) with (endW v T) in * by (unfold v,T;destruct j;reflexivity).
 assert (9<=length (cells (endW v T))) by (unfold v,T;destruct j;cbn;lia).
 assert (Word:isWord (fun r=>leftBy j 0 p ([S0]^^(m-c+g) *> r)) (m+6+g)).
 { exists ([S1]^^7 ++ flat (T1::Y) ++ tc U ++ [S0]^^(m-c+g)). split;[intro r;rewrite O,rs_flat,!Str_app_assoc;reflexivity|].
   rewrite !length_app,!lin3e107_cons.len_p1,flat_len. unfold c,tlen,m in *. cbn [rl rtl] in *. lia. }
 pose proof (StepOKL_trans _ _ _ _ _ _ _ Tr En) as Two. rewrite Nat2N.id,dts_dtsN in Two.
 exists (m-c+g),(m+6+g). split;[|unfold m;lia].
 refine (first_join _ _ _ _ _ _ _ (impact_first t _ _ _ x _ (fun r=>train (endW v T) u g r) _ (tlenN (dtsN u)+(length (cells (endW v T))+g)) Pre Word ltac:(unfold m;lia) _) Two).
 intros i D _. refine (word_impact t v T (S p) Y U (m-c) g i _ (kT_ok j) ltac:(lia) ltac:(fold u;lia) E _ D (fun r=>O _)). fold u. unfold m,c in *. lia.
Qed.
Local Opaque BQ p4.
(* What a register of kind KE or K1 has become when it has read the end of a train. Seen as KE, its head count
   stays at the train of kind K1 and changes at the other two. *)
Lemma mark_row j k h q g : k<>KV -> h<=1 ->
 exists k' q' b',after (k,h,q,2) (endBy j) g=Some (k',exitHead (exitHead (1-exitHead h k) j) k',q',b') /\ q+1+h<=q'<=q+3.
Proof.
 intros K Hh. assert (C:h=0 \/ h=1) by lia.
 destruct j,k;try contradiction;destruct C as [-> | ->];do 3 eexists;(split;[refine (f_equal Some (f_equal2 pair (f_equal2 pair (f_equal2 pair _ _) _) _));reflexivity|unfold sizeOf;cbn [more turn Nat.eqb];lia]).
Qed.
(* A register crosses the word of kind j that a stopped one left. If the contact t wakes the word, the register reads
   the train in it, and the row of the table for the end of that train says what it has become. *)
Theorem cross_frozen r P t j p h q b s k' h' q' b' : (1<=r)%Z -> 9<=p<P -> (BQ (q+p+2)<=p4 p)%Z -> h<=1 -> (forall d,bokP b d -> accepts t d) ->
 margin r (p4 P) (sourceK t) h q b s ->
 after (kind (contact t),nextH t h,nextQ t h q+train_size t (S p),2) (endBy j) (N.of_nat (paid4 P))=Some (k',h',q',b') ->
 exists a len st,lin3f79_base.StepOKL s (fun x=>leftBy j 0 p ([S0]^^a *> x)) len st /\ margin r (p4 P) k' h' q' b' st /\ (lower s -> lower st) /\
  a<=len /\ (Z.of_nat len<=92*p4 p+p4 P)%Z.
Proof.
 intros R Room Fee Hh Acc M Row. set (u:=train_size t (S p)) in *. set (v:=nextQ t h q) in *.
 assert (Ut:p<=u<=S p /\ v<=S q /\ v+u<=q+p+2 /\ kind (contact t)<>KV) by (unfold u,v;clear - Hh;destruct t;cbn;repeat split;first [discriminate|lia]).
 destruct Ut as (Ut & Qt & Vu & Kt).
 pose proof (lin3e216_room.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 pose proof (BQ_up q _ _ Fee ltac:(lia)) as F1. pose proof (BQ_up (v+u) _ _ Fee Vu) as F2. pose proof (BQ_up v _ _ Fee ltac:(lia)) as F3.
 pose proof (lin3e216_room.compare_p4 p u ltac:(lia)) as U1. pose proof (lin3e216_room.compare_p4 u P ltac:(lia)) as U2.
 pose proof (lin3e216_room.compare_p4 (S p) P ltac:(lia)) as U3. rewrite fourS in U3. pose proof (paid4_eq P) as Pay.
 assert (Lu:(8*p4 u-2=Z.of_nat (6*Lp u))%Z) by (pose proof (p4_Lp u) as L1;rewrite fourS in L1;clear - L1;lia).
 destruct (contact_margin r (p4 P) t h q b s (6*Lp u) (nextB t) R ltac:(lia) M ltac:(clear - F1 U1 Lu Big;lia) ltac:(destruct (isV (sourceK t));clear - Lu U1 U2 Big;lia)
   ltac:(rewrite <-room_Z;exact (contact_residue t _ u Acc))) as (a & Pre & Ma & La). fold v in Ma.
 destruct (unit_low r P _ (nextH t h) v (nextB t) a u R ltac:(lia) Kt ltac:(lia) (first_fee _ (nextB t) v u Kt ltac:(lia) ltac:(clear - F3 U1 Big;lia)) Ma) as (d & T & Next & Ld).
 destruct (read_low r (p4 P) _ (nextH t h) (v+u) 2 d (endBy j) (N.of_nat (paid4 P)) _ _ _ _ R ltac:(lia) ltac:(lia) Next ltac:(clear - F2 U3 Pay Big;lia) Row) as (e & E & Good & Le).
 destruct (word_wakes j t p _ _ _ _ _ _ ltac:(lia) Pre T E) as (n & len & Step & Ln).
 exists n,len,e. split;[exact Step|]. split;[exact Good|]. split;[exact (fun Lo=>Le (Ld (La Lo)))|]. split;[exact (proj1 Ln)|].
 pose proof (p4_Lp (S p)) as L1. pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as L2. rewrite <-p4_eq in L2. rewrite !fourS in L1. rewrite fourS in L2. clear - Ln L1 L2 Pay Room Big. lia.
Qed.
(* The same for the train that a dead register of kind j left: no contact, and the row for its end says what the register
   has become. *)
Theorem cross_dead r P j k p h q b s k' h' q' b' : (1<=r)%Z -> 4<=p<P -> (BQ (q+p+2)<=p4 p)%Z -> k<>KV -> margin r (p4 P) k h q b s ->
 after (k,h,q+S (S p),2) (endBy j) (N.of_nat (paid4 P))=Some (k',h',q',b') ->
 exists len st,lin3f79_base.StepOKL s (fun x=>leftBy j 1 p ([S0]^^(paid4 P) *> x)) len st /\ margin r (p4 P) k' h' q' b' st /\ (lower s -> lower st) /\
  paid4 P<=len /\ (Z.of_nat len<=44*p4 p+p4 P)%Z.
Proof.
 intros R Room Fee K M Row. pose proof (lin3e216_room.compare_p4 (S p) P ltac:(lia)) as Pp. pose proof (four_pos p). rewrite fourS in Pp.
 pose proof (lin3e216_room.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. pose proof (paid4_eq P) as Pay.
 pose proof (BQ_up q _ _ Fee ltac:(lia)). pose proof (BQ_up (q+S (S p)) _ _ Fee ltac:(lia)).
 destruct (lin3e366_drop.train_step r P k h q b s (S (S p)) (endBy j) (paid4 P) _ _ _ _ R ltac:(lia) K ltac:(lia) ltac:(rewrite !fourS;lia) M ltac:(lia) Row) as (d & T & Good & Lo).
 do 2 eexists. split;[exact T|]. do 2 (split;[assumption|]). split;[lia|].
 assert (length (cells (endBy j))<=16) by (clear;destruct j;cbn;lia).
 pose proof (mass_formula (S (S p))) as F. pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as L2. rewrite <-p4_eq in L2. rewrite !fourS in *. lia.
Qed.
(* Any register of kind KE or K1 crosses the suffix of an earlier one and keeps its margin. It uses a of the blanks
   behind it. Where the kinds are known, cross_dead and cross_frozen give the exact size. *)
Theorem cross_suffix r P s0 p k h q b s :
 (1<=r)%Z -> 9<=p<P -> (BQ (q+p+2)<=p4 p)%Z -> k<>KV -> (k=K1 -> h=1) -> h<=1 -> margin r (p4 P) k h q b s ->
 exists a len st k' u b',lin3f79_base.StepOKL s (fun r=>suffixAt s0 p ([S0]^^a *> r)) len st /\
  margin r (p4 P) k' (exitHead (exitHead h k) k') u b' st /\ q+p+3<=u<=q+p+5 /\ a<=len /\ (Z.of_nat len<=144*p4 p+p4 P)%Z.
Proof.
 intros R0 Room Cost NV1 Head Hh H. pose proof (lin3e216_room.compare_p4 (S p) P ltac:(lia)) as Pp. pose proof (four_pos p). rewrite fourS in Pp.
 pose proof (lin3e216_room.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. pose proof (paid4_eq P) as Pay. assert (Bg:(256<=p4 P)%Z) by lia.
 assert (Cases:s0=K1 \/ s0<>K1) by (destruct s0;[right|left|right];first [reflexivity|discriminate]).
 assert (Kc:k=KE \/ k=K1) by (destruct k;[left|right|contradiction];reflexivity).
 destruct Cases as [->|S0K].
 - destruct Kc as [-> | ->];[|rewrite (Head eq_refl) in *].
   all: destruct (cross_dead r P K1 _ p _ q b s _ _ _ _ R0 ltac:(lia) Cost NV1 H eq_refl) as (len & d & T & Good & _ & Len).
   all: exists (paid4 P); do 5 eexists; (split;[exact T|]); (split;[exact Good|]).
   all: unfold sizeOf;cbn [more turn Nat.eqb];split;[lia|]; split;lia.
 - destruct (open_any _ _ _ _ _ _ _ R0 Bg H) as (Hd & I & _ & -> & LH & _).
   assert (Pick:exists t,sourceK t=k /\ accepts t (bres I) /\ (k=KE /\ t=FromE \/ k=K1 /\ h=1 /\ (t=FromEven \/ t=FromOdd))).
   { destruct Kc as [-> | ->];[exists FromE;repeat split;auto|]. pose proof (bres_lt I) as Lt. specialize (Head eq_refl).
     destruct (bres I) as [|[|[|[|]]]] eqn:Eb;[exists FromEven|exists FromOdd|exists FromEven|exists FromOdd|lia];cbn;repeat split;auto 6. }
   destruct Pick as (t & Src & Ab & Pick). clear Kc.
   assert (Acc:forall d,bokP (bres I) d -> accepts t d) by (intros d [[_ ->]|[[E _]|[E _]]];pose proof (bres_lt I);[exact Ab|lia|lia]).
   assert (H1:margin r (p4 P) (sourceK t) h q (bres I) (k,Hd,q,I)).
   { rewrite Src. split;[|exact (proj2 H)]. split;[reflexivity|]. split;[exact LH|]. split;[reflexivity|]. left. exact (conj (bres_lt I) eq_refl). }
   assert (Kt:kind (contact t)<>KV /\ nextH t h<=1) by (clear - Hh;destruct t;cbn [contact kind nextH];split;first [discriminate|lia]).
   destruct (mark_row s0 (kind (contact t)) (nextH t h) (nextQ t h q+train_size t (S p)) (N.of_nat (paid4 P)) (proj1 Kt) (proj2 Kt)) as (k' & u' & b' & Row & Sz).
   destruct (cross_frozen r P t s0 p h q _ _ _ _ _ _ R0 Room Cost Hh Acc H1 Row) as (n & len & e & Step & Good & _ & Le).
   exists n,len,e,k',u',b'. split;[destruct s0;[exact Step|contradiction|exact Step]|].
   assert (Cl:exitHead (1-exitHead (nextH t h) (kind (contact t))) s0=exitHead h k /\ q+p+3<=u' <=q+p+5).
   { clear - Pick Sz Hh S0K. destruct s0;[|contradiction|];destruct Pick as [(-> & ->)|(-> & -> & [-> | ->])];cbn [train_size contact kind nextH nextQ exitHead] in *;lia. }
   rewrite (proj1 Cl) in Good. split;[exact Good|]. split;[exact (proj2 Cl)|]. split;lia.
Qed.
(* The first two markers of a train turn a register of kind V, whatever its residue. *)
Lemma turn_two r p q b s : (1<=r)%Z -> 20<=p -> (BQ (S q)<=p4 p)%Z -> b<4 -> margin r (p4 p) KV 1 q b s ->
 exists d k,k<>KV /\ Train s [(6*LpN (S p))%N;(6*LpN p)%N] d /\ margin r (p4 p) k (exitHead 1 k) (S q) 2 d.
Proof.
 intros R P Q C M. pose proof (lin3e216_room.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 assert (G1:(BQ q<=Z.of_N (6*LpN (S p))<=64*p4 p)%Z /\ (BQ q<=Z.of_N (6*LpN p)<=64*p4 p)%Z /\ (BQ (S q)<=Z.of_N (6*LpN p)<=64*p4 p)%Z).
 { pose proof (BQ_up q _ _ Q ltac:(lia)).
   rewrite !room_Z. pose proof (p4_Lp p) as L1. pose proof (p4_Lp (S p)) as L2. rewrite !fourS in *. lia. }
 destruct G1 as (G1 & G2 & G3).
 destruct b as [|[|[|[|b]]]];[| | | |lia].
 - destruct (read_to r _ _ _ _ 0 s Mark _ _ _ _ _ R Big ltac:(lia) M G1 eq_refl) as (d & E & N). rewrite six_res in N.
   destruct (turn_any r _ _ _ 2 d _ R Big (or_introl eq_refl) N G3) as (e & F & O). rewrite six_res in O.
   exists e,KE. split;[discriminate|]. split;[exact (train_cons _ _ _ _ _ E (train_one _ _ _ F))|exact O].
 - destruct (unwrap_r r _ _ _ s _ R Big M (proj1 G1) (proj2 G1)) as (d & E & N). rewrite six_res in N.
   destruct (marker_any r _ K1 _ _ 4 d (6*LpN p)%N R Big ltac:(discriminate) N ltac:(cbn [mkGc];pose proof (BQ_ge q);lia) (proj2 G2)) as (e & F & O). rewrite six_res in O.
   exists e,K1. split;[discriminate|]. split;[exact (train_cons _ _ _ _ _ E (train_one _ _ _ F))|exact O].
 - destruct (turn_any r _ _ _ 2 s _ R Big (or_introl eq_refl) M G1) as (d & E & N). rewrite six_res in N.
   destruct (marker_any r _ KE _ _ 2 d (6*LpN p)%N R Big ltac:(discriminate) N ltac:(cbn [mkGc];lia) (proj2 G2)) as (e & F & O). rewrite six_res in O.
   exists e,KE. split;[discriminate|]. split;[exact (train_cons _ _ _ _ _ E (train_one _ _ _ F))|exact O].
 - destruct (turn_any r _ _ _ 3 s _ R Big (or_intror eq_refl) M G1) as (d & E & N). rewrite six_res in N.
   destruct (marker_any r _ KE _ _ 2 d (6*LpN p)%N R Big ltac:(discriminate) N ltac:(cbn [mkGc];lia) (proj2 G2)) as (e & F & O). rewrite six_res in O.
   exists e,KE. split;[discriminate|]. split;[exact (train_cons _ _ _ _ _ E (train_one _ _ _ F))|exact O].
Qed.
Theorem cross_train r j p q b s : (1<=r)%Z -> 20<=p -> (BQ (S q+p)<=p4 p)%Z -> b<4 -> margin r (p4 p) KV 1 q b s ->
 exists obj len st k u b',lin3f79_base.StepOKL s obj len st /\ obj 0inf=train (endBy j) (S (S p)) 0 0inf /\
  margin r (p4 p) k (exitHead (exitHead 0 j) k) u b' st /\ q+p+2<=u<=q+p+4 /\ (Z.of_nat len<=45*p4 p)%Z.
Proof.
 intros R P Q C M. pose proof (lin3e216_room.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 destruct (turn_two r p q b s R P (BQ_up (S q) _ _ Q ltac:(lia)) C M) as (d & k & K & T & N).
 pose proof (BQ_up (S q) _ _ Q ltac:(lia)). pose proof (paid4_eq p) as Pay.
 destruct (mark_row j k (exitHead 1 k) (S q+p) (N.of_nat (paid4 p)) K ltac:(destruct k;cbn;lia)) as (k' & u & b' & Row & U).
 destruct (lin3e366_drop.train_step r p k _ (S q) 2 d p (endBy j) (paid4 p) _ _ _ _ R Big K ltac:(lia) ltac:(lia) N ltac:(lia) Row) as (st & E & Good & _).
 pose proof (StepOKL_trans _ _ _ _ _ _ _ T E) as V.
 replace (1-exitHead (exitHead 1 k) k) with 0 in Good by (destruct k;reflexivity).
 do 6 eexists. split;[exact V|]. split;[unfold train;rewrite lin3b2_rle.zeros_inf,<-!dts_dtsN;reflexivity|]. split;[exact Good|].
 split;[destruct k;cbn [exitHead Nat.sub] in U;lia|].
 pose proof (mass_formula (S (S p))) as F. unfold trainMass in F. cbn [dtsN app tlenN] in *. unfold trainMass.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as L. rewrite <-p4_eq in L. rewrite !fourS in F. assert (length (cells (endBy j))<=15) by (destruct j;cbn;lia). lia.
Qed.
End lin3h80_wake.

Module lin3h80_last.
Import lin3h80_wake lin3k_phi lin3r_rules lin3e526_join lin3b1_jump lin3e107_cfold lin3e123_tg lin3e714_reserve lin3e626_kind lin3e93_sweep
 lin3e111_marg lin3e213_contact lin3e136_gap lin3e136_fs lin3e136_frz.
Local Open Scope nat_scope.
Local Opaque BQ p4.
(* The end of a register in front of a gap g and any word r: its kind fixes the word that it leaves, its size
   the width, and endGap what it pays beside its mass. *)
Theorem gap_leaf k Hd u V M l g r c : let st:=(k,Hd,u,V) in
 holding st M l ([S0]^^g *> r) c -> length Hd=exitHead 0 k -> endOK st -> (endNeed st<=Z.of_nat g)%Z ->
 exists v dst,(1<=Z.of_nat (v+2)-(Z.of_nat M+endGap st)<=2)%Z /\ c -[tm]->+ dst /\
  exitForm l v (suffixAt k (u-2) ([S0]^^(Z.to_nat (Z.of_nat g-endNeed st)) *> r)) dst.
Proof.
 intros st (W & G & n & R & Sum & ->) Head Ok Need. destruct (gap_end st W G g Ok R Need l [] n r) as (y & Run & Price).
 rewrite Sum in Price. unfold st in *. assert (Eu:u=S (S (u-2))) by (destruct Hd as [|? [|]];cbn in Ok;[| |contradiction];lia). rewrite Eu in Run at 2.
 destruct k,Hd as [|h [|]];try discriminate Head;cbn [endCfg] in *.
 - exists y. eexists. split;[lia|]. split;[exact Run|]. right. reflexivity.
 - exists (S y). eexists. split;[lia|]. split;[exact Run|].
   left. eexists. split;[reflexivity|]. rewrite (Nat.add_comm (S y) 2). unfold lin3t_round.CHr. rewrite lin3w_episodes.rs_rep_nil. reflexivity.
 - exists y. eexists. split;[lia|]. split;[exact Run|]. right. reflexivity.
Qed.
(* On blank tape every gap is there. *)
Corollary blank_leaf y k Hd u V M l c : let st:=(k,Hd,u,V) in
 holding st M l 0inf c -> length Hd=exitHead 0 k -> endOK st -> y+2<=u<=y+4 ->
 (p4 y<=endGap st /\ Z.of_nat M+endGap st<=2048*p4 y)%Z -> crosses y l c.
Proof.
 intros st Hold Head Ok U Price. rewrite <-(lin3b2_rle.zeros_inf (Z.to_nat (endNeed st))) in Hold.
 destruct (gap_leaf k Hd u V M l _ _ c Hold Head Ok ltac:(fold st;lia)) as (v & dst & Pay & Run & Out). fold st in Pay.
 rewrite suffix_blank in Out. exists k,(u-2),v,dst. split;[lia|]. split;[unfold about;lia|]. exact (conj Run Out).
Qed.
(* A margin that holds back more is stronger. *)
Lemma margin_less r X Y k h q b st : (0<=r)%Z -> (Y<=X)%Z -> margin r X k h q b st -> margin r Y k h q b st.
Proof.
 intros R L (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. refine (Z.le_trans _ _ _ B (Z.mul_le_mono_nonneg_l _ _ _ _ _));unfold lin3xs6_rel.nu,lin3xs6_rel.keep;[lia|destruct (isV k);lia].
Qed.
(* Every margin pays for the end. A margin of an eighth of the range leaves a sixteenth of the size, and stays below its upper end. *)
Lemma margin_end r X k u b st : (1<=r)%Z -> (0<=X)%Z -> 21<=u -> margin r X k (exitHead 0 k) u b st ->
 exists Hd V,st=(k,Hd,u,V) /\ length Hd=exitHead 0 k /\ endOK st /\
  (p4 (u-15)<=endGap st<=8*p4 u /\ (r<=8 -> p4 u<=16*endGap st /\ 8*endGap st<=63*p4 u))%Z /\ (0<=endNeed st<=16*p4 u)%Z.
Proof.
 intros R X0 U M. pose proof (BQ_small u U) as Q. pose proof (BQ_ge u) as Q2. pose proof (four_pos u) as Q3.
 destruct M as (F & m & M & L). pose proof (lin3xs6_rel.keep_nn k X X0) as K0.
 destruct st as [[[j Hd] w] V]. destruct F as (-> & Len & -> & _).
 assert (Z0:(0<zl (k,Hd,u,V))%Z) by (unfold zl;destruct Hd;lia).
 pose proof (lin3xs6_rel.cut_cap r _ _ R Z0 L) as Cap.
 assert (Mz:(r<=8 -> zl (k,Hd,u,V)<=16*m)%Z) by (intro R8;unfold lin3xs6_rel.dn,lin3xs6_rel.nu in L;clear - R R8 L K0 Z0;nia).
 assert (Far:(p4 u=1073741824*p4 (u-15))%Z) by (replace u with (15+(u-15)) at 1 by lia;apply p4plus).
 clear L Z0. exists Hd,V. split;[reflexivity|]. split;[exact Len|].
 assert (Lu:(8*Z.of_nat (Lp (u-1))<=3*p4 u)%Z) by (pose proof (p4_Lp (u-1)) as E;replace (S (u-1)) with u in E by lia;lia).
 pose proof (cwx_ub u) as Cw.
 assert (Ts:(-4<=tofs k<=1)%Z) by (destruct k;cbn;lia).
 destruct k,Hd as [|h [|]];try discriminate Len;cbn [zl Mg endOK endGap endNeed freeze_count isV] in *;
  try (destruct M as (H1 & M);destruct h as [|[|]];[| |lia]);change (tlen (kT KE)) with 0;rewrite ?fourS in *;clear - U Q Q2 Q3 Lu Cw Ts Mz M K0 Cap Far;lia.
Qed.
Theorem margin_leaf y r X k u b st s obj len B l c :
 (1<=r<=8)%Z -> (0<=X)%Z -> 21<=u -> margin r X k (exitHead 0 k) u b st ->
 lin3f79_base.StepOKL s obj len st -> holding s B l (obj 0inf) c -> y+2<=u<=y+4 -> (8*Z.of_nat (B+len)<=p4 u)%Z -> crosses y l c.
Proof.
 intros R X0 U M Step Hold Y Mass. pose proof (four_pos y).
 pose proof (lin3e216_room.compare_p4 (2+y) u ltac:(lia)) as P1. pose proof (lin3e216_room.compare_p4 u (4+y) ltac:(lia)) as P2. rewrite p4plus in P1,P2. change (p4 2) with 16%Z in P1. change (p4 4) with 256%Z in P2.
 destruct (margin_end r X k u b st (proj1 R) X0 U M) as (Hd & V & -> & Len & Ok & (_ & Price) & _). specialize (Price (proj2 R)).
 destruct (pass_word _ _ _ _ _ _ _ _ Step Hold) as (d & Run & End).
 destruct (blank_leaf y k Hd u V _ _ _ End Len Ok Y ltac:(lia)) as (s0 & w & v & dst & A & P & Go & Out).
 exists s0,w,v,dst. exact (conj A (conj P (conj (evstep_progress_trans _ _ _ _ Run Go) Out))).
Qed.
(* The same with a gap g and a word r behind it. *)
Theorem margin_gap r0 X k u b st s obj len B l g r c : (1<=r0<=8)%Z -> (0<=X)%Z -> 21<=u -> margin r0 X k (exitHead 0 k) u b st ->
 lin3f79_base.StepOKL s obj len st -> holding s B l (obj ([S0]^^g *> r)) c -> (8*Z.of_nat (B+len)<=p4 u)%Z -> (16*p4 u<=Z.of_nat g)%Z ->
 exists v f dst,(p4 u<=16*Z.of_nat (v+2)<=128*p4 u+32)%Z /\ (Z.of_nat g-16*p4 u<=Z.of_nat f<=Z.of_nat g)%Z /\ c -[tm]->+ dst /\
  exitForm l v (suffixAt k (u-2) ([S0]^^f *> r)) dst.
Proof.
 intros R X0 U M Step Hold Mass Gap. destruct (margin_end r0 X k u b st (proj1 R) X0 U M) as (Hd & V & -> & Len & Ok & (_ & Price) & Need). specialize (Price (proj2 R)).
 destruct (pass_word _ _ _ _ _ _ _ _ Step Hold) as (d & Run & End).
 destruct (gap_leaf k Hd u V _ l g r d End Len Ok ltac:(lia)) as (v & dst & Pay & Go & Out).
 exists v. eexists. exists dst. split;[lia|]. split;[|split;[exact (evstep_progress_trans _ _ _ _ Run Go)|exact Out]]. lia.
Qed.
(* A register in front of a blanks may take them into its gap: its value is lower by a, and a margin of a fifth of the range becomes
   one of an eighth. *)
Lemma take_blanks X Y k Hd q V h b a B l r c : (1<=X)%Z -> (k=KV -> h=1) -> margin 5 X k h q b (k,Hd,q,V) ->
 (64*Z.of_nat a<=p4 q)%Z -> (32*lin3xs6_rel.keep k Y<=Z.of_nat (1+h)*p4 q)%Z -> holding (k,Hd,q,V) B l ([S0]^^a *> r) c ->
 let V':=(V-Z.of_nat a)%Z in holding (k,Hd,q,V') (B+a) l r c /\ margin 8 Y k h q (bres V') (k,Hd,q,V').
Proof.
 intros X0 K ((_ & Len & _) & m & M & L) G P (W & G0 & n & R & Sum & ->) V'. unfold V'. split.
 - exists W,(G0+N.of_nat a)%N,n. split;[exact (lin3e136_ev.join_gap _ _ _ _ _ _ a R)|].
   split;[cbn [clS] in *;lia|]. rewrite <-zeros_add. replace (N.to_nat G0+a) with (N.to_nat (G0+N.of_nat a)) by lia. reflexivity.
 - split;[repeat split;[exact Len|left;exact (conj (lin3e105_skel.bres_lt _) eq_refl)]|]. exists (m-Z.of_nat a)%Z.
   subst h. destruct Hd as [|x [|]];[| |contradiction];cbn [length] in P;unfold zl,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep in *;cbn [Mg] in *;
     (split;[clear L;lia|]);clear M;destruct k;cbn [isV] in *;try (specialize (K eq_refl);cbn [length] in K;congruence);clear - X0 G P L;lia.
Qed.
(* A register that has crossed an object with a blanks finds g there: the rest joins its gap. *)
Lemma open_gap X Y k h q b s obj a len st B l g r c : (1<=X)%Z -> (k=KV -> h=1) -> margin 5 X k h q b st ->
 lin3f79_base.StepOKL s (fun r=>obj ([S0]^^a *> r)) len st -> a<=g -> (64*Z.of_nat g<=p4 q)%Z -> (32*lin3xs6_rel.keep k Y<=Z.of_nat (1+h)*p4 q)%Z -> holding s B l (obj ([S0]^^g *> r)) c ->
 exists Hd V d,c -[tm]->* d /\ holding (k,Hd,q,V) (B+len+(g-a)) l r d /\ margin 8 Y k h q (bres V) (k,Hd,q,V).
Proof.
 intros X0 K M Step A G P Hold. replace g with (a+(g-a)) in Hold by lia. rewrite zeros_add in Hold.
 destruct st as [[[j Hd] w] V]. pose proof M as ((-> & _ & -> & _) & _).
 destruct (pass_word _ _ _ _ _ _ _ _ Step Hold) as (d & Run & Next). exists Hd,(V-Z.of_nat (g-a))%Z,d.
 exact (conj Run (take_blanks X Y k Hd q V h b (g-a) _ l r d X0 K M ltac:(lia) P Next)).
Qed.
(* The price of a crossing is small against the range at the other side of the word. *)
Lemma cross_cost p q : 9<=p -> q<=3*p -> (BQ (q+p+2)<=p4 p)%Z.
Proof.
 intros P Q. rewrite BQ_lin. pose proof (p4plus 4 (p-4)) as E. replace (4+(p-4)) with p in E by lia. change (p4 4) with 256%Z in E.
 pose proof (lin3e38_lvk.p4_lin (p-4) ltac:(lia)) as L. rewrite <-p4_eq in L. lia.
Qed.
(* A register that has crossed the suffix s ends there, with a gap g and any word r behind it. *)
Theorem cross_gap r0 s p q a len k' u b' st e B l g r c : (1<=r0<=8)%Z -> 9<=p -> p+6<=q<=3*p ->
 lin3f79_base.StepOKL st (fun x=>suffixAt s p ([S0]^^a *> x)) len e -> margin r0 (p4 (S p)) k' (exitHead 0 k') u b' e -> q+p+3<=u<=q+p+5 ->
 a<=len -> (Z.of_nat len<=144*p4 p+p4 (S p))%Z ->
 (Z.of_nat B<=256*p4 q)%Z -> holding st B l (suffixAt s p ([S0]^^g *> r)) c -> (32*p4 u<=Z.of_nat g)%Z ->
 exists v f dst,(p4 u<=16*Z.of_nat (v+2)<=128*p4 u+32)%Z /\ (Z.of_nat g-32*p4 u<=Z.of_nat f<=Z.of_nat g)%Z /\
  c -[tm]->+ dst /\ exitForm l v (suffixAt k' (u-2) ([S0]^^f *> r)) dst.
Proof.
 intros R P Q Step Good U A Len Mass Hold G. pose proof (four_pos p) as P0. rewrite fourS in Len.
 pose proof (lin3e216_room.compare_p4 (6+p) q ltac:(lia)) as C. pose proof (lin3e216_room.compare_p4 (6+q) u ltac:(lia)) as D.
 rewrite p4plus in C,D. change (p4 6) with 4096%Z in C,D.
 assert (Eg:suffixAt s p ([S0]^^g *> r)=suffixAt s p ([S0]^^a *> [S0]^^(g-a) *> r)) by (rewrite <-zeros_add;do 3 f_equal;lia). rewrite Eg in Hold.
 destruct (margin_gap r0 (p4 (S p)) k' u b' e st _ len B l (g-a) r c R ltac:(rewrite fourS;lia) ltac:(lia) Good Step Hold ltac:(lia) ltac:(lia))
  as (v & f & dst & Pay & Gap & Run & Out).
 exists v,f,dst. split;[exact Pay|]. split;[lia|]. exact (conj Run Out).
Qed.
Corollary cross_blank r0 s p q k h b st B l c : (1<=r0<=8)%Z -> 9<=p -> p+6<=q<=3*p -> k<>KV -> exitHead h k=0 -> h<=1 ->
 margin r0 (p4 (S p)) k h q b st -> (Z.of_nat B<=256*p4 q)%Z -> holding st B l (suffix s p) c -> crosses (p+q+1) l c.
Proof.
 intros R P Q K Hh H1 M Mass Hold. rewrite <-(suffix_blank s p (Z.to_nat (32*p4 (q+p+5)))) in Hold.
 destruct (cross_suffix r0 (S p) s p k h q b st ltac:(lia) ltac:(lia) (cross_cost p q P ltac:(lia)) K ltac:(intros ->;change (1-h=0) in Hh;lia) H1 M)
  as (a & len & e & k' & u & b' & Step & Good & U & A & Len). rewrite Hh in Good.
 pose proof (cross_gap r0 s p q a len k' u b' st e B l _ _ c R P Q Step Good U A Len Mass Hold) as Go.
 pose proof (lin3e216_room.compare_p4 u (q+p+5) ltac:(lia)) as Up. pose proof (lin3e216_room.compare_p4 (2+(p+q+1)) u ltac:(lia)) as C1.
 pose proof (lin3e216_room.compare_p4 u (4+(p+q+1)) ltac:(lia)) as C2. rewrite p4plus in C1,C2. change (p4 2) with 16%Z in C1. change (p4 4) with 256%Z in C2.
 destruct (Go ltac:(lia)) as (v & f & dst & Pay & _ & Run & Out). rewrite suffix_blank in Out.
 exists k',(u-2),v,dst. split;[lia|]. split;[unfold about;lia|]. exact (conj Run Out).
Qed.
End lin3h80_last.

Module lin3e621_exit.
Import lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e107_cfold lin3e133_frzb lin3e136_fs lin3e17_any lin3e51_wakef lin3e213_contact
 lin3e216_room lin3e401_scale lin3e476_step lin3e626_kind lin3e714_reserve lin3e136_gap lin3h80_wake lin3h80_last lin3e105_skel lin3e126_read
 lin3e51_wake lin3e214_end lin3e93_sweep lin3e136_frz lin3e131_frzt1.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
(* With no blank before the frozen word it extends the register, whose value stays large under either head digit. *)
Lemma zero_row q p h I B l c : far_scale q p -> 20<=p -> (p4 q<=4*(I+Z.of_nat h*p4 (S q)))%Z -> bres I=0 -> (Z.of_nat B<=p4 (S (p+q)))%Z ->
 holding (KV,[h],q,I) B l (right_at K1 p) c -> crosses (p+q) l c.
Proof.
 intros (_ & _ & Q) P Low M Cap. change (right_at K1 p) with (fzB (S p) ([S1] *> 0inf)). intros (W & G & n & R & Sum & ->).
 remember (S p) as r eqn:Er. set (y:=r+q). assert (Yo:p4 y=(4*p4 (p+q))%Z) by (rewrite <-fourS;f_equal;unfold y;lia). rewrite fourS in Cap. pose proof (four_pos r). pose proof (four_pos (p+q)). pose proof (four_pos y).
 pose proof (lin3e38_lvk.p4_lin y ltac:(unfold y;lia)) as Lin. rewrite <-p4_eq in Lin. pose proof (compare_p4 4 q ltac:(lia)) as Q4. change (p4 4) with 256%Z in Q4.
 pose proof (proj1 (proj2 (proj2 R))) as HH. destruct (landingC KV [h] q I W G R ltac:(unfold lval;rewrite M;cbn [hv];lia)) as (X & NE & L & _ & E & j & Run).
 pose proof (Run l n (fzB r ([S1] *> 0inf))) as Path. pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ (fun l0 r0=>Run l0 n r0)) as Paid. rewrite !lin3e107_cons.len_p1 in Paid. set (a:=j+n) in *. unfold lval in E. cbn [hv] in E.
 set (T:=pC::pA::blk r (Lp r-2)). set (Y:=X++T).
 assert (LT:length T=S (S r)) by (unfold T;cbn [length];rewrite blk_len;reflexivity).
 assert (LY:length Y=2+y) by (unfold Y,y;rewrite length_app,L,LT;lia).
 assert (Floor:(2*p4 y<=Ew Y)%Z).
 { pose proof (lin3c1_entry.Ew_lb T) as D. unfold Y. rewrite Ew_app,LT,<-p4_eq. rewrite LT,<-p4_eq in D.
   replace (p4 y) with (p4 r*p4 q)%Z by (unfold y;rewrite p4plus;reflexivity). rewrite !fourS in *.
   pose proof (Z.mul_le_mono_nonneg_l (p4 q) (4*Ew X) (p4 r) ltac:(lia) ltac:(rewrite M in E;lia)). pose proof (Z.mul_le_mono_nonneg_l 256 (p4 q) (p4 r) ltac:(lia) Q4). lia. }
 pose proof (lin3c1_entry.Ew_ub Y) as Top. rewrite LY,<-p4_eq,fourS in Top.
 assert (End:holding (K1,[h],2+y,(Ew Y-Z.of_nat h*p4 (S (2+y)))%Z) (a+cl K1 [h] Y+0) l 0inf (cfgR l a (regV [h] X) (tc (vtail X) *> fzB r ([S1] *> 0inf)))).
 { exists Y,0%N,a. split;[|split;[reflexivity|]].
   - split;[intro K;rewrite K in LY;discriminate|]. split;[exact LY|]. split;[exact HH|]. unfold Eh. cbn [hv]. rewrite LY,<-p4_eq. lia.
   - unfold cfgR,CHr. rewrite (frozen_V_g0_ident r [h] X _ ltac:(lia) NE). reflexivity. }
 pose proof (p4plus 2 y) as Yy. change (p4 2) with 16%Z in Yy. apply Nat.leb_le in HH.
 destruct (blank_leaf (p+q) K1 [h] (2+y) _ _ l _ End eq_refl ltac:(cbn [endOK];lia) ltac:(lia)) as (s & w & v & dst & A & Pd & Go & Out).
 { cbn [endGap]. assert (-4<=tofs K1<=1)%Z by (cbn;lia). cbn [clS] in Sum,Paid. rewrite cl_P,LY by (try discriminate;apply Nat.leb_le;exact HH). cbn [hc]. change (tlen (kT K1)) with 1.
   pose proof (lin3s9_fresh.cellsW_le Y) as C. rewrite LY in C. rewrite !fourS in *.
   assert (Hh:h=0 \/ h=1) by lia. destruct Hh as [-> | ->];lia. }
 exists s,w,v,dst. refine (conj A (conj Pd (conj (evstep_progress_trans _ _ _ _ _ Go) Out))). cbn [cfgS]. rewrite M in Path. exact Path.
Qed.
(* The register behind the crossed train meets the far word. *)
Theorem far_leaf j v z s b0 m l c :
 22<=v -> far_scale z v -> b0<4 -> margin 8 (p4 (S v)) KV 1 z b0 s -> (Z.of_nat m<=p4 (v+z))%Z ->
 holding s m l (right_at j v) c -> crosses (v+z) l c.
Proof.
 intros V Scale Lb M Mass Hold. pose proof Scale as (S1 & S2 & S3). pose proof (scale_square v S1) as Sq. pose proof (four_pos v). pose proof (fourS v) as Sv.
 pose proof (compare_p4 (6+v) z ltac:(lia)) as C1. rewrite p4plus in C1. change (p4 6) with 4096%Z in C1.
 pose proof (compare_p4 z (v+z) ltac:(lia)) as C2.
 assert (Done:forall X obj len st k w b,(0<=X)%Z -> lin3f79_base.StepOKL s obj len st -> obj 0inf=right_at j v ->
   margin 8 X k (exitHead 0 k) w b st -> z+v+2<=w<=z+v+4 -> (Z.of_nat len<=180*p4 v)%Z -> crosses (v+z) l c).
 { intros X obj len st k w b X0 Step Eq Good Sz Len. rewrite <-Eq in Hold. pose proof (compare_p4 (2+(v+z)) w ltac:(lia)) as C3. rewrite p4plus in C3. change (p4 2) with 16%Z in C3.
   exact (margin_leaf (v+z) 8 X k w b st _ _ _ _ _ _ ltac:(lia) X0 ltac:(lia) Good Step Hold ltac:(lia) ltac:(lia)). }
 assert (Train:j<>K1 -> crosses (v+z) l c).
 { intro J. destruct (cross_train 8 j v z _ _ ltac:(lia) ltac:(lia) ltac:(rewrite lin3e123_tg.BQ_lin;clear - S1 S2 S3 V Sq;nia) Lb (margin_less 8 (p4 (S v)) (p4 v) _ _ _ _ _ ltac:(lia) ltac:(lia) M)) as (obj & len & st & k & w & b & Step & E & Good & Sz & Len).
   replace (exitHead 0 j) with 0 in Good by (destruct j;[reflexivity|contradiction|reflexivity]).
   exact (Done (p4 v) _ _ _ _ _ _ ltac:(lia) Step ltac:(rewrite E;destruct j;[reflexivity|contradiction|reflexivity]) Good Sz ltac:(lia)). }
 destruct j;[exact (Train ltac:(discriminate))| |exact (Train ltac:(discriminate))]. clear Train.
 destruct (Nat.eq_dec b0 0) as [Zero|Pos].
 - destruct s as [[[k Hd] q] J],M as ((-> & Len & -> & Bk) & m0 & M & L). destruct Hd as [|h [|]];try discriminate Len.
   unfold lin3e111_marg.zl,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep in L. cbn [isV] in L. destruct M as (_ & M).
   exact (zero_row z v h J m l c Scale ltac:(lia) ltac:(rewrite fourS;lia) ltac:(clear - Bk Zero;unfold bokP in Bk;lia) ltac:(rewrite fourS;lia) Hold).
 - set (t:=match b0 with 1=>FromV1 | 2=>FromV2 | _=>FromV3 end).
   assert (Vt:(sourceK t=KV /\ kind (contact t)=KE /\ nextH t 1=0 /\ nextQ t 1 z=z) /\ v<=train_size t (S v)<=S v /\ forall d,bokP b0 d -> accepts t d).
   { unfold t,bokP. clear - Pos Lb. destruct b0 as [|[|[|[|]]]];cbn;repeat split;try discriminate;try lia;intros;lia. }
   destruct Vt as ((Vt & Kt & Ht & Qt) & Ut & Acc). rewrite <-Vt in M.
   destruct (cross_frozen 8 (S v) t K1 v 1 z b0 s KV 0 (3+(z+train_size t (S v))) _ ltac:(lia) ltac:(lia) ltac:(rewrite lin3e123_tg.BQ_lin;clear - S1 S2 S3 V Sq;nia) (le_n 1) Acc M ltac:(rewrite Kt,Ht,Qt;reflexivity)) as (a & len & st & Step & Good & _ & _ & Len).
   exact (Done (p4 (S v)) _ _ _ KV _ _ ltac:(lia) Step ltac:(cbv beta;rewrite lin3b2_rle.zeros_inf;reflexivity) Good ltac:(lia) ltac:(lia)).
Qed.
End lin3e621_exit.

Module lin3h09_side.
Import lin3e25_body lin3d25_train lin3d28_dd.
Definition wordRear r (death:bool) p f :=
 if death then train Long p f r else lin3m2_ahalf.WOv p *> [S0]^^f *> r.
Lemma fin_word r a p f : Fin r -> Fin (wordRear r a p f).
Proof.
 intro F. destruct a;unfold wordRear.
 - exact (Fin_train _ _ _ _ F).
 - apply Fin_app,Fin_pow,F.
Qed.
End lin3h09_side.
